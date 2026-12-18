# Alperin weight conjecture

[**Download the complete Lean 4 project**](Alperin-weight-conjecture.zip) · [Statement comparison](StatementAudit.md) · [Nanoda results](Nanoda-verification.txt)

The formalisation proves the numerical blockwise Alperin weight conjecture in the modular formulation. For each prime, finite group and block over an algebraically closed field of that characteristic, the number of simple module classes equals the number of weight classes belonging to that block.

The archive contains the full source tree, including 1,229 Lean files, the pinned Lake manifest, a proof guide, dependency notices and licenses, the separate statement audit and the verification records. GitHub’s **Download ZIP** wraps these files in an outer archive. Extract `Alperin-weight-conjecture.zip` to get the buildable project.

## Check the proof

Run the following commands in the extracted directory containing `lakefile.toml`. The toolchain file selects Lean 4.33.1.

```sh
lake exe cache get
lake build Oka Heights AWC
lake env lean --trust=0 Audit.lean
lake env lean --trust=0 StatementAudit.lean
lake env lean --trust=0 --run Replay.lean
```

The main theorem is `AWC.alperin_weight_conjecture` in `AWC/Alperin.lean`. The proposition is defined in `AWC/Statement.lean`. See the README inside the archive for a guide to the proof and [Nanoda.md](Nanoda.md) for independent checking instructions.

## Verification

| Check | Record |
| --- | --- |
| Build, axiom audit and Lean kernel replay | [Verification.txt](Verification.txt) |
| Nanoda check of the main proof, 149,605 declarations | [Nanoda-verification.txt](Nanoda-verification.txt) |
| Equivalence with the modular weight-pair formulation, 17,150 declarations | [Lean source](StatementAudit.lean) and [verification log](StatementAudit-verification.txt) |

The [statement comparison](StatementAudit.md) explains the mathematical correspondence with ordinary defect-zero characters and indicates the scope of the Lean check.

The proof follows a shortened manuscript based on [OpenAI’s *The Blockwise Alperin Weight Conjecture*](https://github.com/openai/math/tree/main/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026). See `THIRD_PARTY.md` in the project for the origins and licenses of the Oka and Heights modules.

SHA-256 of `Alperin-weight-conjecture.zip`

```text
f47d59a093bb654221a3a231dbf8dd2f43b481fbe3d740f11479f7e8f236d427
```
