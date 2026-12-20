# Three Lanes · revision 2 · local verification

The [submission ZIP](indago.zip) was tested locally with [Indago at 5411ece](https://github.com/ae-hackathons/indago/tree/5411ece1c63b38e4ed3aba070a323145e93eec06). Hosted review has not run. The general 4/3 conjecture remains open.

- Intake selected paper.tex, source_problem.md, one Lean project with four modules and two Python verifiers. No open intake questions or unplaced files remained.
- Lean and Mathlib 4.19.0 compiled the project. Indago’s Check.lean replayed **57 theorem declarations** including generated declarations. Zero kernel errors, rejections or nonstandard axioms. See the [summary](kernel-summary.json).
- [Ports](Ports.lean) proves cut and violation equivalence under the stated normalization. [Switches](Switches.lean) proves the contact graph criterion for merge sequences. [RingBound](RingBound.lean) proves the upper and lower numerical certificates given the structural hypotheses. [Lanes](Lanes.lean) covers inequalities in the earlier three-chain proof.
- The 198 integer DP checks in rings.py include 66 matching worst-case examples. The original experiment checked 71 optimal tour values, 1,092 walk certificates and 125 browser settings.

Sections 4 and 9 of the [paper](paper.pdf) distinguish formal lemmas from the arguments on paper, including graph constructions and their interpretation. Kernel replay establishes neither correspondence to the paper nor research priority. See the [previous revision](https://github.com/ae-hackathons/three-lanes/tree/408aa29) for the original experiment.

ZIP SHA-256 is `7762721aa84e9d49fba57e2cc9cedc95ff3990240122a9076cf9b7edc63b160c`.
