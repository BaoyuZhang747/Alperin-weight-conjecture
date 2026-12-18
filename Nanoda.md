# Independent proof checking with Nanoda

After following the [Lean build instructions](README.md#checking-the-project), the two checks below can be run independently in the project root. The [main verification record](Nanoda-verification.txt) and [statement audit record](StatementAudit-verification.txt) include the declaration counts, axiom lists and output from the original runs. References to ZIP files in the records identify the original distribution packages. A checkout has all the Lean sources needed for a fresh export.

## Tools

The original runs used [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) at commit `15f6055e299ad5b89345e533cc2192f4cc00f659`, built using Lean 4.33.1, and [Nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.31 as distributed with Lean 4.37.0 for Windows. Use the project’s pinned Lean version when building the project and the exporter.

Put `lean4export` and `nanoda_bin` on the search path or substitute their full paths. Use a shell with byte-preserving redirection such as Bash or PowerShell 7.4 or later. The main export uses about 2 GB of disk space. The statement audit uses about 82 MB. Both generated files are ignored by Git.

## Main proof

```sh
lake env lean4export AWC.WeightClasses -- AWC.alperin_weight_conjecture AWC.blockwise AWC.blockwise_card AWC.blockwise_equiv > weights.ndjson
nanoda_bin nanoda.json
```

The original check accepted 149,605 declarations. It includes the numerical statement, blockwise identity, cardinality equality and existence of a bijection.

## Statement audit

```sh
lake env lean --trust=0 -o .lake/build/lib/lean/StatementAudit.olean StatementAudit.lean
lake env lean4export StatementAudit -- AWC.StatementAudit.conjecture_iff_pairs AWC.StatementAudit.weight_orbits_finite AWC.StatementAudit.restriction_action AWC.pCore_eq_of_projective_simple AWC.blockwise_iff_radical AWC.SimpleClass.existsUnique > statement.ndjson
nanoda_bin nanoda-statement.json
```

The original check accepted 17,150 declarations. The [statement comparison](StatementAudit.md) describes the scope of the two-way equivalence.

Both configurations require failure for axioms outside `propext`, `Classical.choice` and `Quot.sound`. They hide proof bodies in the printed output while checking the full terms. Check the exit status, the printed declarations, the listed axioms and the final success message.
