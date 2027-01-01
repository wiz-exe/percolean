"use client";

import { useCallback, useEffect, useRef, useState } from "react";
import { PICTURE_BYTES } from "@/lib/launch";
import { Plate } from "./Plate";

const EDGE = 512;

/// The picture as it will be stored: a square of at most 512 pixels, drawn again in the browser. That proves that it is a
/// picture, takes the place where a photo was taken out of the file, and makes it small. A GIF stays as it is, because drawing
/// it would stop it.
async function prepare(file: File): Promise<Blob> {
  if (file.size > 12_000_000) throw new Error("The picture is larger than 12 MB.");
  if (file.type === "image/gif") {
    if (file.size > PICTURE_BYTES) throw new Error("A GIF can have 1 MB at most.");
    return file;
  }
  let bitmap: ImageBitmap;
  try {
    bitmap = await createImageBitmap(file);
  } catch {
    throw new Error("This file is not a picture.");
  }
  const side = Math.min(bitmap.width, bitmap.height);
  const canvas = document.createElement("canvas");
  canvas.width = canvas.height = Math.min(EDGE, side);
  canvas
    .getContext("2d")!
    .drawImage(bitmap, (bitmap.width - side) / 2, (bitmap.height - side) / 2, side, side, 0, 0, canvas.width, canvas.height);
  bitmap.close();
  const small = await new Promise<Blob | null>((done) => canvas.toBlob(done, "image/webp", 0.9));
  if (!small || small.size > PICTURE_BYTES) throw new Error("The picture is too large.");
  return small;
}

/// The plate of the coin, with a place for its picture in the middle: pick, drop or paste one.
export function PictureField({ plate, url, onPicture, disabled, missing }: {
  /// The address that decides what is painted.
  plate: string;
  url?: string;
  onPicture: (picture: Blob, url: string) => void;
  disabled?: boolean;
  /// The form was sent without a picture.
  missing?: boolean;
}) {
  const input = useRef<HTMLInputElement>(null);
  const [problem, setProblem] = useState<string>();
  const [over, setOver] = useState(false);

  const take = useCallback(
    async (file: File | undefined) => {
      if (!file) return;
      try {
        const picture = await prepare(file);
        setProblem(undefined);
        onPicture(picture, URL.createObjectURL(picture));
      } catch (error) {
        setProblem(error instanceof Error ? error.message : "This picture does not work.");
      }
    },
    [onPicture],
  );

  useEffect(() => {
    if (disabled) return;
    const paste = (e: ClipboardEvent) => {
      const file = [...(e.clipboardData?.files ?? [])].find((f) => f.type.startsWith("image/"));
      if (file) void take(file);
    };
    window.addEventListener("paste", paste);
    return () => window.removeEventListener("paste", paste);
  }, [take, disabled]);

  const look = `${url ? "" : "hover:bg-pale/45"} ${missing ? "text-down" : ""}`;
  return (
    <div>
      <input
        ref={input}
        type="file"
        accept="image/png,image/jpeg,image/gif,image/webp"
        hidden
        onChange={(e) => {
          void take(e.target.files?.[0]);
          e.target.value = "";
        }}
      />
      <div
        className={`group rounded-full transition-transform duration-300 ${over ? "scale-[1.03]" : ""}`}
        onDragOver={(e) => {
          e.preventDefault();
          setOver(true);
        }}
        onDragLeave={() => setOver(false)}
        onDrop={(e) => {
          e.preventDefault();
          setOver(false);
          if (!disabled) void take(e.dataTransfer.files[0]);
        }}
      >
        <Plate key={plate} address={plate} sold={1} gilt={false} picture={url} fresh>
          <button
            type="button"
            disabled={disabled}
            onClick={() => input.current?.click()}
            aria-label={url ? "Change the picture" : "Add a picture"}
            className={`absolute inset-0 rounded-full font-sans text-[1.0625rem] font-semibold leading-tight transition-colors ${look}`}
          >
            {!url && (
              <>
                Add a
                <br />
                picture
              </>
            )}
          </button>
        </Plate>
      </div>
      {problem && (
        <p role="alert" className="mt-4 text-[0.9375rem] text-down">
          {problem}
        </p>
      )}
    </div>
  );
}
