# Lean formalizations

Each project has its own Lake configuration, pinned dependencies, and verification instructions.

| Project | Scope | Proofs |
| --- | --- | --- |
| [`ec-dlog-ram`](ec-dlog-ram/) | Elliptic curve search with a $\sqrt{12}$ bound on arithmetic RAM charges | [Theorem](ec-dlog-ram/certified/ECSolve/PaperSphereEndToEnd.lean) · [Cost model](ec-dlog-ram/certified/PAPER.md) |
| [`ec-dlog-sqrt12`](ec-dlog-sqrt12/) | Conditional tape and time bounds for the single-tape $\sqrt{12}$ argument | [Tape locality](ec-dlog-sqrt12/LocalTape.lean) · [Time bound](ec-dlog-sqrt12/RateSqrtTwelve.lean) · [Specification comparison](ec-dlog-sqrt12/AgainstV1.lean) |
| [`ec-dlog-lean`](ec-dlog-lean/) | Deterministic elliptic curve search in $L_q[1/2,c]$ bit time for some $c>0$ | [Specification](ec-dlog-lean/certified/ECSolve/Specification.lean) · [Theorem](ec-dlog-lean/certified/ECSolve/Verification.lean) · [Proof checks](ec-dlog-lean/checks/) |
| [`ec-dlog`](ec-dlog/) | Selected elliptic-curve identities and conditional reductions | [Scope](ec-dlog/README.md) · [Original modules](ec-dlog/formal/ECIdentity.lean) · [New checks](ec-dlog/research/) |
| [`binary-dlog`](binary-dlog/) | Polynomial time for binary fields, including an explicit single-tape bound | [Statement](binary-dlog/formal/BinaryPT/PublicStatement.lean) · [Theorem](binary-dlog/formal/BinaryPT/Solve.lean) · [Bit specification](binary-dlog/bare/BitDLPStatement.lean) · [Numerical bound](binary-dlog/priced/SingleStatement.lean) |
| [`dlog`](dlog/) | Finite-field discrete logarithms in polynomial space | [Field theorem](dlog/DLog/Polyspace/DiscreteLog.lean#L91) · [Adaptive solver](dlog/DLog/Polyspace/MomentTransform.lean#L181) · [Prime fields](dlog/verification/PrimeField.lean#L68) · [Declaration index](dlog/formalization.yaml) · [Verification](dlog/verification/) |

For `ec-dlog` use the [assembly and audit instructions](../scripts/ec-dlog/README.md). Run Lake commands from the project directory. For `binary-dlog` use [the formal directory](binary-dlog/formal/). For `dlog` start in `lean/dlog/` for the discrete logarithm proofs.

[All results](../CONTENTS.md)
