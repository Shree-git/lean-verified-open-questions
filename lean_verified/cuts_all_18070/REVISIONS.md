# CUTS_EXACT_ALL v1.1 changes

This is a documentation-only revision. The theorem, proof dependencies, computations and outputs are unchanged. Line numbers below refer to v1.1.

| File and lines | Change and reason |
|---|---|
| `NOTE.md:6,44,49` | Distinguish the source’s construction for \(ab\le n\) from this note’s extension for \(ab>n\), both in the summary and at the start of the construction. Identify the citation as main.tex lines 830–996 of v1 rather than lines of the HTML rendering. |
| `NOTE.md:83` | State why substitution of the upper bound on \(D\) is valid: each expression decreases on \(D\ge0\). |
| `NOTE.md:93` | Explain how the dummy zero bounds the adjacent middle-block endpoints, hence the scores on either side of each break. |
| `NOTE.md:190` | Add an optional direct check of the balancing inequality by splitting at the integer \(x_t\), including the zero-count endpoint. The original transfer proof remains intact. |
| `NOTE.md:199–201` | Call the residual profile’s middle count \(c\) to avoid reusing \(t=j-s\) from the inverse argument. |
| `VERIFICATION.md:5` | Record the Python and GNU C++ versions used for the shipped outputs, without changing the compared transcripts. |
| `VERIFICATION.md:9` | Distinguish the supplementary algebra certificates from the finite checks used in the proof. |
| `VERIFICATION.md:23` | Record the external unpruned checks at 23 and pruned decision checks at 25, clearly marked as reviewer reports outside the proof. |
| `CLEARANCE.md:25` | Record the additional 21:55 UTC main-branch, research-branch and issue search, and distinguish the unrelated tournamented major-index question in issue 1263. |
| `SHA256SUMS:22–23,25` | Update only the hashes of the three revised Markdown files. |

This change log is a separate attachment. The archive’s fixed file inventory is unchanged. All programs, `CHECK.sh`, `SOURCE_READING.md`, certificates, mathematical input pins, positive transcripts and tamper transcripts are byte-identical to v1.

- v1 archive SHA-256: `9d9b8dbf8786ca8ef41b1d990e5a9a90cd11fcf9013088f56943ad2797868ef0`
- v1.1 archive SHA-256: `bf3beefd6c1112c9e3fc022fcb6f17511654b903d24db343c9721e3ae41ae802`

AI checks only; not Lean-verified; no priority claim.
