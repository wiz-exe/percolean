/// Every coin is a porcelain plate. What is painted on it comes from the coin's address and from nothing else: the same address
/// always gives the same plate, and a copy of a coin under another address looks different.
///
/// A plate has the radius 100 and its middle at 0, 0. The painting is one sector or two in turn, repeated around the middle, so
/// a plate is a few paths and not thousands. The brush leaves four kinds of marks: dark lines, a wash, a pale wash, and white
/// that was left out of a dark band.

export interface Cell {
  line: string;
  wash: string;
  pale: string;
  white: string;
}

export interface Plate {
  /// How often the painting repeats.
  sectors: number;
  /// Two sectors that take turns, or the same one twice. They point up, to -y.
  cells: readonly [Cell, Cell];
  /// Small differences between the sectors, as a hand makes them: degrees and scale.
  hand: readonly { turn: number; scale: number }[];
  /// A border of solid colour, if there is one: radius of its middle and width.
  band?: readonly [number, number];
  /// Thin lines around: radius and width.
  rings: readonly (readonly [number, number])[];
}

/// The picture in the middle.
export const WELL = 50;
/// The field with the flowers, and the border outside of it.
const FIELD = [56, 79] as const;
const BORDER = [82.5, 91.5] as const;

type Point = readonly [number, number];
/// From the space of a motif to the plate.
type Place = (x: number, y: number) => Point;
type Layer = keyof Cell;

// chance

/// Numbers from 0 to 1 that depend on every letter of the text (cyrb128 and sfc32, both public domain).
export function diceOf(text: string): () => number {
  let [a, b, c, d] = [1779033703, 3144134277, 1013904242, 2773480762];
  for (let i = 0; i < text.length; i++) {
    const k = text.charCodeAt(i);
    a = b ^ Math.imul(a ^ k, 597399067);
    b = c ^ Math.imul(b ^ k, 2869860233);
    c = d ^ Math.imul(c ^ k, 951274213);
    d = a ^ Math.imul(d ^ k, 2716044179);
  }
  const next = () => {
    const t = (((a + b) | 0) + d) | 0;
    d = (d + 1) | 0;
    a = b ^ (b >>> 9);
    b = (c + (c << 3)) | 0;
    c = (c << 21) | (c >>> 11);
    c = (c + t) | 0;
    return (t >>> 0) / 4294967296;
  };
  for (let i = 0; i < 12; i++) next();
  return next;
}

// the brush

/// Points on a smooth curve through the given ones (Catmull-Rom).
function smooth(points: readonly Point[], steps = 5): Point[] {
  const out: Point[] = [];
  for (let i = 0; i < points.length - 1; i++) {
    const [p, q, r, s] = [points[Math.max(0, i - 1)], points[i], points[i + 1], points[Math.min(points.length - 1, i + 2)]];
    for (let n = 0; n < steps; n++) {
      const t = n / steps;
      const at = (k: 0 | 1) => {
        const [square, cube] = [2 * p[k] - 5 * q[k] + 4 * r[k] - s[k], 3 * q[k] - p[k] - 3 * r[k] + s[k]];
        return 0.5 * (2 * q[k] + (r[k] - p[k]) * t + square * t * t + cube * t ** 3);
      };
      out.push([at(0), at(1)]);
    }
  }
  out.push(points[points.length - 1]);
  return out;
}

/// A closed outline as a path, with steps of a tenth.
function outline(points: readonly Point[]): string {
  let [x, y] = [0, 0];
  const text = points.map(([px, py], i) => {
    const [nx, ny] = [Math.round(px * 10), Math.round(py * 10)];
    const [dx, dy] = [nx - x, ny - y];
    [x, y] = [nx, ny];
    return `${i === 0 ? "M" : "l"}${dx / 10} ${dy / 10}`;
  });
  return `${text.join("")}z`;
}

type Shape = "leaf" | "even" | "drop";
/// How thick a stroke is along its way: thin at both ends, equal, or thick at the start.
const PRESSURE: Record<Shape, (t: number) => number> = {
  leaf: (t) => Math.sin(Math.PI * Math.min(0.98, Math.max(0.02, t))) ** 0.7,
  even: (t) => (t < 0.08 ? 0.55 + t * 5.6 : t > 0.92 ? 0.55 + (1 - t) * 5.6 : 1),
  drop: (t) => (1 - t) ** 0.65 * Math.min(1, 0.45 + t * 6),
};

class Brush {
  readonly cell: Cell = { line: "", wash: "", pale: "", white: "" };
  #place: Place = (x, y) => [x, y];

  on(place: Place): this {
    this.#place = place;
    return this;
  }

  /// One stroke of `width` along the points. `flat`: with corners instead of curves.
  stroke(layer: Layer, points: readonly Point[], width: number, shape: Shape = "leaf", flat = false): this {
    const way = (flat ? [...points] : smooth(points)).map(([x, y]) => this.#place(x, y));
    const left: Point[] = [];
    const right: Point[] = [];
    way.forEach(([x, y], i) => {
      const [ax, ay] = way[Math.max(0, i - 1)];
      const [bx, by] = way[Math.min(way.length - 1, i + 1)];
      const long = Math.hypot(bx - ax, by - ay) || 1;
      const half = (width / 2) * PRESSURE[shape](i / (way.length - 1));
      const [nx, ny] = [(-(by - ay) / long) * half, ((bx - ax) / long) * half];
      left.push([x + nx, y + ny]);
      right.push([x - nx, y - ny]);
    });
    this.cell[layer] += outline([...left, ...right.reverse()]);
    return this;
  }

  /// A filled form with a smooth edge, or with corners.
  form(layer: Layer, points: readonly Point[], corners = false): this {
    const round = corners ? points : smooth([...points, points[0]], 4);
    this.cell[layer] += outline(round.map(([x, y]) => this.#place(x, y)));
    return this;
  }

  /// `size` in units of the plate.
  dot(layer: Layer, x: number, y: number, size: number): this {
    const [cx, cy] = this.#place(x, y);
    const around = Array.from({ length: 9 }, (_, i): Point => {
      const a = (i / 9) * 2 * Math.PI;
      return [cx + Math.sin(a) * size, cy - Math.cos(a) * size];
    });
    this.cell[layer] += outline(around);
    return this;
  }

  /// The same on both sides of x = 0.
  both(draw: (side: -1 | 1) => void): this {
    draw(-1);
    draw(1);
    return this;
  }
}

/// x from -1 to 1 along the edge, y from 0 to 1 outward, upright in the middle of a sector.
const upright = (angle: number, base: number, half: number, height: number, flip = false): Place => {
  const [sin, cos] = [Math.sin(angle), Math.cos(angle)];
  return (x, y) => {
    const [along, out] = [x * half, base + (flip ? 1 - y : y) * height];
    return [along * cos + out * sin, along * sin - out * cos];
  };
};

/// x from 0 to 1 along the arc between two angles, y from 0 to 1 between two radii.
const bent = (from: number, to: number, inner: number, outer: number): Place => (x, y) => {
  const [a, r] = [from + (to - from) * x, inner + (outer - inner) * y];
  return [r * Math.sin(a), -r * Math.cos(a)];
};

// the motifs of the field

type Motif = (b: Brush, wild: number) => void;

const leaves = (b: Brush, reach: number, y: number, width = 2.6) =>
  b.both((s) => {
    b.stroke("wash", [[0, y], [s * reach * 0.5, y + 0.05], [s * reach * 0.86, y + 0.26], [s * reach, y + 0.44]], width);
    b.stroke("line", [[0, y], [s * reach * 0.46, y + 0.01], [s * reach * 0.84, y + 0.2], [s * reach, y + 0.44]], 0.8);
  });

const tulip: Motif = (b, wild) => {
  leaves(b, 0.82 + wild * 0.18, 0.04);
  b.stroke("line", [[0, 0], [0.05, 0.2], [0, 0.42]], 1.3, "even");
  b.form("pale", [
    [0, 0.36], [-0.36, 0.48], [-0.42, 0.74], [-0.32, 0.99], [-0.13, 0.84],
    [0, 0.98], [0.13, 0.84], [0.32, 0.99], [0.42, 0.74], [0.36, 0.48],
  ]);
  b.form("wash", [[0, 0.42], [-0.17, 0.62], [-0.13, 0.84], [0, 1], [0.13, 0.84], [0.17, 0.62]]);
  b.both((s) => {
    b.stroke("line", [[0, 0.36], [s * 0.36, 0.47], [s * 0.42, 0.74], [s * 0.32, 1]], 1.5);
    b.stroke("line", [[s * 0.32, 1], [s * 0.17, 0.84], [s * 0.16, 0.62]], 0.9);
    b.stroke("line", [[0, 0.44], [s * 0.17, 0.64], [s * 0.12, 0.86], [0, 1.02]], 0.9);
  });
};

const carnation: Motif = (b, wild) => {
  const petals = 5;
  leaves(b, 0.7 + wild * 0.2, 0.02, 1.7);
  b.stroke("line", [[0, 0], [-0.04, 0.2], [0, 0.4]], 1.2, "even");
  for (let i = 0; i < petals; i++) {
    const [from, to] = [-1.25 + (i * 2.5) / petals, -1.25 + ((i + 1) * 2.5) / petals];
    const at = (a: number, r: number): Point => [Math.sin(a) * r * 0.86, 0.42 + Math.cos(a) * r * 0.58];
    const mid = (from + to) / 2;
    const quarter = (to - from) / 4;
    const left = [at(from + 0.03, 0.9), at(from + quarter, 1.02), at(from + quarter * 1.5, 0.88)];
    const edge = [...left, at(mid, 1.05), at(to - quarter * 1.5, 0.88), at(to - quarter, 1.02), at(to - 0.03, 0.9)];
    b.form(i % 2 ? "pale" : "wash", [at(mid, 0.12), ...edge], true);
    b.stroke("line", [at(from, 0.1), at(from, 0.92)], 0.8);
    b.stroke("line", [at(from, 0.92), ...edge.slice(1, -1), at(to, 0.92)], 0.8, "even", true);
    b.stroke("line", [at(mid, 0.45), at(mid, 0.8)], 0.7);
  }
  b.stroke("line", [[0.74 * 0.95, 0.42 + 0.29], [0, 0.44]], 0.8);
  b.form("line", [[0, 0.3], [-0.13, 0.42], [-0.07, 0.52], [0.07, 0.52], [0.13, 0.42]]);
};

const lotus: Motif = (b, wild) => {
  const petal = (lean: number, long: number, wide: number, layer: Layer) => {
    const [sin, cos] = [Math.sin(lean), Math.cos(lean)];
    const at = (x: number, y: number): Point => [x * cos + y * sin, 0.16 + y * cos * 0.98 - x * sin * 0.6];
    const left = [at(0, 0), at(-wide, long * 0.45), at(-wide * 0.7, long * 0.78)];
    b.form(layer, [...left, at(0, long), at(wide * 0.7, long * 0.78), at(wide, long * 0.45)]);
    b.both((s) => b.stroke("line", [at(0, 0), at(s * wide, long * 0.45), at(s * wide * 0.7, long * 0.78), at(0, long + 0.02)], 0.95));
  };
  b.both((s) => petal(s * 1.18, 0.78, 0.13, "pale"));
  b.both((s) => petal(s * 0.68, 0.84, 0.16, "pale"));
  petal(0, 0.82, 0.2 + wild * 0.05, "wash");
  b.stroke("line", [[0, 0.5], [0, 0.84]], 0.8);
  b.stroke("line", [[-0.55, 0.12], [0, 0.04], [0.55, 0.12]], 1.5);
};

const sprig: Motif = (b, wild) => {
  b.stroke("line", [[0, 0], [0.08 * (wild - 0.5), 0.45], [0, 0.94]], 1.1, "even");
  for (const [i, y] of [0.08, 0.32, 0.56].entries()) {
    b.both((s) => {
      const reach = 0.86 - i * 0.18;
      b.stroke(i % 2 ? "line" : "wash", [[0, y], [s * reach * 0.55, y + 0.1], [s * reach, y + 0.34]], 3.4 - i * 0.5);
      if (i % 2 === 0) b.stroke("line", [[0, y], [s * reach * 0.6, y + 0.07], [s * reach, y + 0.34]], 0.7);
    });
  }
  b.stroke("line", [[0, 0.76], [0.02, 0.9], [0, 1.03]], 2.6);
  b.both((s) => b.dot("line", s * 0.3, 0.98, 1.05));
};

const cloud: Motif = (b) => {
  b.form("pale", [
    [0, 0.32], [-0.3, 0.22], [-0.7, 0.3], [-0.8, 0.56], [-0.5, 0.74], [-0.3, 0.7], [-0.24, 0.92],
    [0, 1], [0.24, 0.92], [0.3, 0.7], [0.5, 0.74], [0.8, 0.56], [0.7, 0.3], [0.3, 0.22],
  ]);
  b.both((s) => {
    const curl: Point[] = [[s * 0.54, 0.75], [s * 0.34, 0.6], [s * 0.48, 0.46], [s * 0.6, 0.54]];
    b.stroke("line", [[0, 0.3], [s * 0.34, 0.2], [s * 0.74, 0.3], [s * 0.82, 0.56], ...curl], 1.4);
    b.stroke("line", [[s * 0.3, 0.68], [s * 0.27, 0.9], [0, 1.01]], 1.4);
    b.stroke("line", [[0, 0.86], [s * 0.13, 0.76], [s * 0.07, 0.62], [0, 0.66]], 0.9);
  });
  b.stroke("wash", [[0, 0.34], [0.12, 0.16], [-0.1, 0.02], [-0.46, 0.04]], 2.2, "drop");
};

const fish: Motif = (b) => {
  b.form("pale", [[-0.52, 0.48], [-0.2, 0.7], [0.24, 0.76], [0.62, 0.62], [0.76, 0.5], [0.62, 0.36], [0.24, 0.24], [-0.2, 0.3]]);
  b.stroke("wash", [[-0.46, 0.5], [-0.1, 0.7], [0.34, 0.72], [0.72, 0.52]], 2.8);
  b.stroke("line", [[-0.56, 0.48], [-0.18, 0.72], [0.28, 0.77], [0.78, 0.5]], 1.2);
  b.stroke("line", [[-0.56, 0.5], [-0.18, 0.28], [0.28, 0.22], [0.78, 0.5]], 1);
  b.stroke("line", [[0.42, 0.72], [0.34, 0.5], [0.42, 0.27]], 0.9);
  for (const x of [-0.18, 0, 0.18]) b.stroke("line", [[x, 0.62], [x - 0.07, 0.49], [x, 0.36]], 0.7);
  b.dot("line", 0.56, 0.55, 0.95);
  b.stroke("line", [[-0.5, 0.49], [-0.74, 0.72], [-0.96, 0.9]], 2.4, "drop");
  b.stroke("line", [[-0.5, 0.49], [-0.74, 0.28], [-0.96, 0.12]], 2.4, "drop");
  b.stroke("wash", [[0.02, 0.76], [0.1, 0.94], [-0.16, 1]], 1.6);
  b.stroke("wash", [[0.1, 0.24], [0.06, 0.08], [-0.16, 0.04]], 1.4);
};

const butterfly: Motif = (b, wild) => {
  b.both((s) => {
    b.form("pale", [[0, 0.5], [s * 0.3, 0.82], [s * 0.74, 1], [s * 0.94, 0.78], [s * 0.62, 0.54]]);
    b.form("wash", [[0, 0.46], [s * 0.42, 0.46], [s * (0.6 + wild * 0.1), 0.2], [s * 0.42, 0.02], [s * 0.16, 0.2]]);
    b.stroke("line", [[0, 0.52], [s * 0.3, 0.84], [s * 0.74, 1.01], [s * 0.95, 0.78], [s * 0.6, 0.53], [0, 0.49]], 1.1);
    b.stroke("line", [[0, 0.46], [s * 0.44, 0.46], [s * (0.61 + wild * 0.1), 0.2], [s * 0.42, 0.01], [s * 0.14, 0.2], [0, 0.42]], 0.9);
    b.dot("line", s * 0.64, 0.8, 1.3);
    b.stroke("line", [[s * 0.03, 0.7], [s * 0.1, 0.9], [s * 0.26, 1.02]], 0.6, "even");
  });
  b.stroke("line", [[0, 0.16], [0, 0.44], [0, 0.72]], 2.2);
};

const star: Motif = (b) => {
  const corner = (i: number, r: number): Point => [Math.sin((i * Math.PI) / 8) * r * 0.62, 0.5 + Math.cos((i * Math.PI) / 8) * r * 0.5];
  const around = (r: number, dent: number) => Array.from({ length: 16 }, (_, i) => corner(i, i % 2 ? r * dent : r));
  b.form("pale", around(1, 0.76), true);
  b.stroke("line", [...around(1, 0.76), corner(0, 1), corner(1, 0.76)], 1.1, "even", true);
  b.form("wash", around(0.62, 0.7), true);
  b.stroke("line", [...around(0.62, 0.7), corner(0, 0.62)], 0.7, "even", true);
  b.dot("line", 0, 0.5, 1.4);
  b.both((s) => b.dot("line", s * 0.8, 0.5, 0.9));
};

const pomegranate: Motif = (b, wild) => {
  leaves(b, 0.9, 0.02, 3);
  b.form("pale", [[0, 0.14], [-0.36, 0.26], [-0.46, 0.5], [-0.3, 0.74], [0, 0.82], [0.3, 0.74], [0.46, 0.5], [0.36, 0.26]]);
  b.form("wash", [[0, 0.26], [-0.18, 0.38], [-0.2, 0.56], [0, 0.72], [0.2, 0.56], [0.18, 0.38]]);
  b.both((s) => {
    b.stroke("line", [[0, 0.12], [s * 0.38, 0.25], [s * 0.47, 0.5], [s * 0.3, 0.75], [0, 0.83]], 1.3);
    b.stroke("line", [[0, 0.24], [s * 0.19, 0.38], [s * 0.2, 0.57], [0, 0.73]], 0.7);
    b.stroke("line", [[s * 0.06, 0.8], [s * 0.12, 0.9], [s * (0.24 + wild * 0.06), 1]], 1.6, "drop");
  });
  b.stroke("line", [[0, 0.8], [0, 1.02]], 1.4, "drop");
  for (const [x, y] of [[0, 0.4], [-0.07, 0.52], [0.07, 0.52], [0, 0.62]]) b.dot("line", x, y, 0.7);
};

const FLOWERS: readonly Motif[] = [tulip, carnation, lotus, sprig, cloud, fish, butterfly, star, pomegranate];

// between the motifs

const twig: Motif = (b) => {
  b.stroke("line", [[0, 0], [0, 0.62]], 0.9, "even");
  b.both((s) => {
    b.stroke("wash", [[0, 0.1], [s * 0.4, 0.22], [s * 0.72, 0.5]], 2.6);
    b.stroke("line", [[0, 0.32], [s * 0.26, 0.46], [s * 0.4, 0.74]], 1.7);
  });
  b.stroke("line", [[0, 0.56], [0, 0.86]], 2.1);
};
/// Three balls: an old sign of luck on Turkish plates.
const balls: Motif = (b) => {
  for (const [x, y] of [[0, 0.62], [-0.42, 0.28], [0.42, 0.28]]) {
    b.dot("line", x, y, 2.3);
    b.dot("white", x + 0.05, y + 0.03, 0.95);
  }
};
const bud: Motif = (b) => {
  b.stroke("line", [[0, 0], [0.04, 0.3]], 0.9, "even");
  b.form("wash", [[0, 0.24], [-0.34, 0.42], [-0.2, 0.7], [0, 0.86], [0.2, 0.7], [0.34, 0.42]]);
  b.both((s) => b.stroke("line", [[0, 0.22], [s * 0.36, 0.42], [s * 0.2, 0.7], [0, 0.9]], 0.9));
};
const diamond: Motif = (b) => {
  b.form("pale", [[0, 0.16], [-0.4, 0.5], [0, 0.84], [0.4, 0.5]], true);
  b.stroke("line", [[0, 0.14], [-0.42, 0.5], [0, 0.86], [0.42, 0.5], [0, 0.14], [-0.1, 0.22]], 0.9, "even", true);
  b.dot("line", 0, 0.5, 1.1);
};
const GAPS: readonly Motif[] = [twig, balls, bud, diamond];

// borders: one step of them, x and y from 0 to 1

type Edge = (b: Brush, layer: Layer) => void;

const scales: Edge = (b, l) => {
  b.stroke(l, [[0, 0], [0.12, 0.62], [0.5, 0.96], [0.88, 0.62], [1, 0]], 1, "even");
  b.stroke(l, [[0.26, 0], [0.34, 0.36], [0.5, 0.54], [0.66, 0.36], [0.74, 0]], 0.8, "even");
};
const lappets: Edge = (b, l) => {
  b.stroke(l, [[0.05, 0], [0.06, 0.5], [0.3, 0.8], [0.5, 1.02]], 1, "even");
  b.stroke(l, [[0.95, 0], [0.94, 0.5], [0.7, 0.8], [0.5, 1.02]], 1, "even");
  b.stroke(l, [[0.5, 0.06], [0.5, 0.62]], 2.8, "drop");
};
const fret: Edge = (b, l) => {
  b.stroke(l, [[0, 0.1], [0.84, 0.1], [0.84, 0.88], [0.26, 0.88], [0.26, 0.45], [0.56, 0.45]], 1.15, "even", true);
  b.stroke(l, [[0.84, 0.1], [1, 0.1]], 1.15, "even", true);
};
const lattice: Edge = (b, l) => {
  b.stroke(l, [[0, 0], [1, 1]], 0.8, "even", true);
  b.stroke(l, [[0, 1], [1, 0]], 0.8, "even", true);
  b.dot(l, 0.5, 0.14, 0.75);
  b.dot(l, 0.5, 0.86, 0.75);
  b.dot(l, 0, 0.5, 0.95);
};
const waves: Edge = (b, l) => {
  b.stroke(l, [[0, 0.16], [0.42, 0.14], [0.74, 0.44], [0.62, 0.82], [0.32, 0.78], [0.32, 0.5], [0.5, 0.5]], 1.3);
  b.stroke(l, [[0.36, 0.12], [0.7, 0.02], [1, 0.16]], 1.1, "even");
};
const slants: Edge = (b, l) => {
  b.stroke(l, [[0.06, 0.02], [0.34, 0.42], [0.86, 0.96]], 2.5);
  b.dot(l, 0.72, 0.24, 0.8);
};
const teeth: Edge = (b, l) => {
  b.form(l, [[0.04, 0], [0.5, 0.92], [0.96, 0]], true);
  b.dot(l, 0, 0.8, 0.85);
};
const coins: Edge = (b, l) => {
  const petal = (from: Point, to: Point) => b.stroke(l, [from, to], 1.9);
  petal([0, 0.5], [0.5, 1]);
  petal([0.5, 1], [1, 0.5]);
  petal([1, 0.5], [0.5, 0]);
  petal([0.5, 0], [0, 0.5]);
  b.dot(l, 0.5, 0.5, 0.8);
};
const EDGES: readonly Edge[] = [scales, lappets, fret, lattice, waves, slants, teeth, coins];

// a plate

const SECTORS = [8, 8, 10, 10, 12, 12, 14, 16];

/// The plate of a coin, from its address.
export function plateOf(address: string): Plate {
  const chance = diceOf(address);
  const pick = <T>(list: readonly T[]): T => list[Math.floor(chance() * list.length)];
  const sectors = pick(SECTORS);
  const step = (2 * Math.PI) / sectors;
  const [first, second] = [pick(FLOWERS), pick(FLOWERS)];
  const gap = pick(GAPS);
  const edge = pick(EDGES);
  const [panels, dark, hangs, inTurn] = [chance() < 0.34, chance() < 0.42, chance() < 0.5, chance() < 0.6];
  const [wild, spread] = [chance(), 0.62 + chance() * 0.16];
  const repeats = Math.round((38 + chance() * 14) / sectors);

  const half = (step * (FIELD[0] + FIELD[1])) / 4;
  const height = FIELD[1] - FIELD[0];
  const draw = (motif: Motif): Cell => {
    const b = new Brush();
    // A wide sector would pull a flower apart, so it is never much wider than high.
    motif(b.on(upright(0, FIELD[0] + 0.6, Math.min(half * spread, height * 0.86), height - 1.4)), wild);
    if (panels) {
      const side = bent(step / 2, step / 2 + 0.001, FIELD[0], FIELD[1] + 0.8);
      const shifted = (by: number): Place => (x, y) => {
        const [px, py] = side(x, y);
        return [px + Math.cos(step / 2) * by, py + Math.sin(step / 2) * by];
      };
      for (const by of [-0.9, 0.9]) b.on(shifted(by)).stroke("line", [[0, 0], [0, 1]], 0.75, "even", true);
    } else {
      const wide = Math.min(half * (1 - spread) * 1.5, 7.5);
      const high = Math.min(height * 0.74, wide * 2.5);
      gap(b.on(upright(step / 2, hangs ? FIELD[1] - high : FIELD[0] + 1, wide, high, hangs)), wild);
    }
    for (let i = 0; i < repeats; i++) {
      const at = (n: number) => -step / 2 + (step * n) / repeats;
      edge(b.on(bent(at(i), at(i + 1), BORDER[0] + 0.7, BORDER[1] - 0.7)), dark ? "white" : "line");
    }
    return b.cell;
  };
  const cell = draw(first);

  return {
    sectors,
    cells: [cell, inTurn && second !== first ? draw(second) : cell],
    hand: Array.from({ length: sectors }, () => ({ turn: (chance() - 0.5) * 1.6, scale: 1 + (chance() - 0.5) * 0.012 })),
    band: dark ? [(BORDER[0] + BORDER[1]) / 2, BORDER[1] - BORDER[0]] : undefined,
    rings: [
      [WELL + 1.2, 1.3],
      [WELL + 3.4, 0.5],
      [FIELD[1] + 1.7, 0.6],
      [BORDER[0] - 0.4, 0.9],
      [BORDER[1] + 0.4, 0.9],
    ],
  };
}

/// The seams of a broken plate that was mended with gold, as lines: one crack from edge to edge, and two that leave it.
export function crackOf(address: string): string {
  const chance = diceOf(`crack ${address}`);
  const edge = (a: number): Point => [98 * Math.sin(a), -98 * Math.cos(a)];
  const walk = (from: Point, to: Point, steps: number, wild: number): Point[] => {
    const [dx, dy] = [to[0] - from[0], to[1] - from[1]];
    const long = Math.hypot(dx, dy);
    return Array.from({ length: steps + 1 }, (_, i) => {
      const t = i / steps;
      const off = i === 0 || i === steps ? 0 : (chance() - 0.5) * wild;
      return [from[0] + dx * t - (dy / long) * off, from[1] + dy * t + (dx / long) * off];
    });
  };
  const start = chance() * 2 * Math.PI;
  const end = start + Math.PI * (0.8 + chance() * 0.4);
  const main = walk(edge(start), edge(end), 11, 17);
  const sides = [
    walk(main[4], edge(start + (end - start) * (0.3 + chance() * 0.2)), 5, 11),
    walk(main[7], edge(start - (2 * Math.PI - (end - start)) * (0.4 + chance() * 0.25)), 6, 11),
  ];
  return [main, ...sides].map((way) => way.map(([x, y], i) => `${i ? "L" : "M"}${x.toFixed(1)} ${y.toFixed(1)}`).join("")).join("");
}
