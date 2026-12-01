/** How much of a drop is minted: a cell for each print when there are few enough to count by eye,
 * a bar otherwise. */
export function Meter({ minted, cap }: { minted: bigint; cap: bigint }) {
  const label = `${minted} of ${cap} minted`;
  if (cap <= 120n) {
    const n = Number(cap);
    const m = Number(minted);
    return (
      <div className={n <= 40 ? 'cells few' : 'cells'} style={{ '--n': n } as React.CSSProperties} role="img" aria-label={label}>
        {Array.from({ length: n }, (_, i) => (
          <i key={i} className={i < m ? 'on' : i === m ? 'next' : undefined} />
        ))}
      </div>
    );
  }
  const share = cap > 0n ? Number((minted * 1000n) / cap) / 10 : 0;
  return (
    <div className="bar-meter" role="img" aria-label={label}>
      <span style={{ width: `${share}%` }} />
    </div>
  );
}
