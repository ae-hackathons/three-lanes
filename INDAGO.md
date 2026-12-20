# Three Lanes · revision 3 · local verification

The [submission ZIP](indago.zip) was tested locally with [Indago at 5411ece](https://github.com/ae-hackathons/indago/tree/5411ece1c63b38e4ed3aba070a323145e93eec06). Hosted review has not run. The general 4/3 conjecture remains open.

- Intake selected paper.tex, source_problem.md, one Lean project with five modules and three Python verifiers. No open intake questions or unplaced files remained.
- Lean and Mathlib 4.19.0 compiled the project. Indago’s Check.lean replayed **71 theorem declarations** including generated declarations. Zero kernel errors, rejections or nonstandard axioms. See the [summary](kernel-summary.json).
- [Ports](Ports.lean) proves cut and violation equivalence under the stated normalization. [Switches](Switches.lean) proves the contact graph criterion for merge sequences. [RingBound](RingBound.lean) proves the upper and lower numerical certificates given the structural hypotheses. [Lanes](Lanes.lean) covers inequalities in the earlier three-chain proof.
- [Align](Align.lean) verifies two-edge cut coordination, distinct owners, splicing and averaging lemmas. Edmonds’ theorem and the complete graph construction remain on paper. The tests in networks.py checked 362 networks, 1,122 walks, and all 1,431 two-edge deletions for the cost-test obstruction.
- The 198 integer DP checks in rings.py include 66 matching worst-case examples. The original experiment checked 71 optimal tour values, 1,092 walk certificates and 125 browser settings.

Sections 4, 9 and 13 of the [paper](paper.pdf) distinguish formal lemmas from the arguments on paper, including graph constructions and their interpretation. Kernel replay establishes neither correspondence to the paper nor research priority. See the [previous revision](https://github.com/ae-hackathons/three-lanes/tree/408aa29) for the original experiment.

ZIP SHA-256 is `aa1fa2da639e016d8b43cad68a5461ec18f9939ed3d3af16a6b49b28436db380`.
