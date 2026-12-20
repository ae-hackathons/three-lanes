# Three Lanes · local verification

The [submission ZIP](indago.zip) was tested locally with the [Indago source at 5411ece](https://github.com/ae-hackathons/indago/tree/5411ece1c63b38e4ed3aba070a323145e93eec06). Hosted review has not run.

- Intake selected paper.tex and source_problem.md, one Lean project and one verifier. No open intake questions or unplaced files remained.
- Lean and Mathlib 4.19.0 compiled Lanes.lean. Indago’s Check.lean replayed one module with 16 theorem declarations including generated declarations. Zero kernel errors, rejections or nonstandard axioms. See the [summary](kernel-summary.json).
- The six named axiom audits cover row rigidity, the cross-walk cost implication, equality of the total bound, parity summation, support error and interior slack. All use only standard axioms. The full graph theorem is proved in the paper. The checker does not establish correspondence to that theorem or research priority.
- The standalone Python tests reproduced 71 exact tour values and 1,092 walk certificates. The JavaScript tests checked 125 interactive settings.

ZIP SHA-256 is `bbb1c080d8ef7b7cd3fa233cbfdf3129b783a84adc2a855e9ca74f014b1f1b3e`.
