import { Check } from '@/components/Icons';

type Props = {
  /** The steps' names. */
  steps: readonly string[];
  step: number;
  /** For each step from 1: done (reached and valid), and whether it can be gone to now. */
  done: (s: number) => boolean;
  canGo: (s: number) => boolean;
  /** Reached and passed, but wrong now: your own wallet in the split, found at the review. */
  wrong: (s: number) => boolean;
  go: (s: number) => void;
};

/** The five steps, numbered like the edition on a print: where you are, what is done, what is left.
 * A done step can be gone back to. */
export function StepIndicator({ steps, step, done, canGo, wrong, go }: Props) {
  return (
    <nav className="stepper" aria-label="Steps to create a drop">
      <ol>
        {steps.map((label, i) => {
          const s = i + 1;
          const current = s === step;
          const isDone = !current && done(s);
          const isWrong = !current && !isDone && wrong(s);
          const state = current ? 'current' : isDone ? 'done' : isWrong ? 'wrong' : 'todo';
          const status = current ? 'current step' : isDone ? 'done' : isWrong ? 'needs a change' : 'not done yet';
          const body = (
            <>
              <span className="stepper-dot" aria-hidden="true">{isDone ? <Check /> : isWrong ? '!' : s}</span>
              <span className="stepper-label">
                <span className="visually-hidden">Step {s}: </span>
                {label}
                <span className="visually-hidden">, {status}</span>
              </span>
            </>
          );
          return (
            <li key={label} className={state}>
              {!current && canGo(s) ? (
                <button type="button" onClick={() => go(s)}>{body}</button>
              ) : (
                <span className="stepper-item" aria-current={current ? 'step' : undefined}>{body}</span>
              )}
            </li>
          );
        })}
      </ol>
    </nav>
  );
}
