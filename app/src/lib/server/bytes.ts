/// The body of a request or of an answer. Undefined if it has more than `most` bytes: they are counted while they come in, because the
/// header with the length can be missing or wrong.
export async function bytesOf(message: Request | Response, most: number): Promise<Uint8Array<ArrayBuffer> | undefined> {
  const { headers, body } = message;
  if (Number(headers.get("content-length") ?? 0) > most) {
    // Else the other side goes on sending. Of a request the rest has to come, or the browser never sees the answer.
    if (message instanceof Response) await message.body?.cancel();
    return undefined;
  }
  const bytes = new Uint8Array(most);
  let size = 0;
  const reader = body?.getReader();
  while (reader) {
    const { done, value } = await reader.read();
    if (done) break;
    if (size + value.length > most) {
      await reader.cancel();
      return undefined;
    }
    bytes.set(value, size);
    size += value.length;
  }
  return bytes.slice(0, size);
}
