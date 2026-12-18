# Does the Lean statement match the blockwise Alperin weight conjecture?

**Yes, for the numerical conjecture, block by block.** The Lean proof concludes the usual modular form. An additional Lean proof establishes a two-way equivalence with a formulation using actual conjugacy classes of pairs. The comparison with defect-zero ordinary characters below uses standard representation theory outside Lean.

## The benchmark

For every finite group $G$, prime $p$ and $p$-block $B$, the prediction is

$$
|\operatorname{IBr}(B)| =
\left|\{(Q,\varphi)\text{ belonging to }B\}/G\right|,
$$

where the right side means the **number of orbits**. Here $N=N_G(Q)$, $Q$ is a $p$-subgroup and $\varphi$ is an irreducible ordinary character of $N/Q$ with $\varphi(1)_p=|N/Q|_p$. If $c$ is the block of the inflated character of $N$, membership in $B$ means $c^G=B$ under Brauer block induction.

I used [Schulte, §§2.1–2.2, Definition 2.8 and Conjecture 2](https://kluedo.ub.rptu.de/frontdoor/deliver/index/docId/4225/file/Dissertation_Schulte.pdf#page=31), which attributes the statement to [Alperin, *Weights for finite groups* (1987), p. 371](https://doi.org/10.1090/pspum/047.1/933373), and [Malle, §4.1, Conjecture 4.1](https://agag-malle.math.rptu.de/~malle/download/locglob.pdf#page=11). I could not inspect the original 1987 page directly. [G. R. Robinson’s *Alperin conjecture*](https://encyclopediaofmath.org/wiki/Alperin_conjecture) states the modular version used for the independent Lean check.

## What Lean proves

In the original project, `AWC/Alperin.lean` gives `AWC.alperin_weight_conjecture` the type `AWC.AlperinWeightConjecture`. In `AWC/Statement.lean` this ranges over every prime, algebraically closed field of that characteristic, finite group and block. There are no restrictions on defect groups. [StatementAudit.lean](StatementAudit.lean) proves `AWC.StatementAudit.conjecture_iff_pairs` in both directions by comparing the two sides **separately for each block**.

| Potential mismatch | Check |
| --- | --- |
| What is a block? | `primitive_iff` proves that `IsBlock` means precisely a nonzero central idempotent admitting no decomposition into two nonzero orthogonal central idempotents. |
| Could the left side count presentations of modules? | `AWC.SimpleClass.existsUnique` proves that every simple module has exactly one class up to module isomorphism. `card_simples` identifies the classes where the block acts nontrivially with the original count. |
| Does a weight go to the right block? | `assigned_iff` proves that the projected Brauer image acts as the identity on a quotient simple exactly when the Brauer image acts nontrivially on its inflation. `restriction_action` also proves the coefficient-restriction identity used below. |
| Does summing over subgroup classes overcount pairs? | `orbitEquiv` constructs a bijection to simultaneous conjugacy classes of pairs. Once $Q$ is fixed, its stabilizer $N$ acts by inner automorphisms of $N/Q$, preserving every module isomorphism class. `card_orbits` gives the numerical equality. |
| Do all $p$-subgroups contribute? | The trivial subgroup is included. `AWC.pCore_eq_of_projective_simple` proves that any contributing $Q$ satisfies $Q=O_p(N)$. `AWC.blockwise_iff_radical` proves that keeping just radical classes gives the same assertion. |
| Could infinite cardinalities silently become zero? | `AWC/Simple.lean` proves finiteness for simple classes of finite group algebras. `weight_orbits_finite` proves it for the orbit set. |

## Why ordinary characters give the same count

This part is a mathematical argument. The new Lean proof starts on the modular side of these correspondences.

1. Over an algebraically closed field $k$ of characteristic $p$, irreducible Brauer characters in $B$ correspond to simple $kG$-modules in $B$. For the quotient $N/Q$, each defect-zero block contains one ordinary irreducible character and one projective simple module. Reduction in a splitting modular system takes the former to the latter, and every projective simple occurs this way. See [Webb, *A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf#page=168) and [Lynd–Semeraro, §4, Theorem 4.1 and preceding discussion](https://doi.org/10.1017/fms.2023.53).

2. **The correspondence preserves the assigned block.** Inflate a stable lattice affording $\varphi$ along $N\to N/Q$. Reducing the lattice before or after inflation gives the same inflated simple module $S$, since only the group action changes. The lifted central idempotent of $c$ acts as identity on the lattice, so its reduction acts as identity on $S$. Thus the inflated ordinary character and inflated modular simple have the same $N$-block $c$. Conjugating the action also commutes with reduction, so this correspondence respects the orbits.

3. Write $b$ for the idempotent of $B$, $s_N$ for restriction of coefficients to $N$, and $\pi:kN\to k[N/Q]$ for projection. For every $z\in Z(kG)$,

   $$
   \pi(s_N(z))=\pi(\operatorname{Br}_Q(z)).
   $$

   Indeed, each coset $nQ$ is stable under conjugation by $Q$. The coefficients of $z$ are constant on its orbits. Every nonfixed orbit contributes zero in characteristic $p$, leaving just the terms in the centralizer. This is the identity behind `restriction_action`.

4. The central character $\lambda_c$ is the scalar action on $S$, which factors through $\pi$. Hence $\lambda_c\circ s_N$ agrees with the action through $\pi\circ\operatorname{Br}_Q$, a unital algebra homomorphism on the center. It is therefore the central character of a unique block of $G$. By [Brauer’s definition of block induction, §3.8](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctblocks/doc/chap3.html), it is $\lambda_B$ precisely when $c^G=B$. Evaluating at $b$ distinguishes $B$ from all other blocks. Thus the projected idempotent selects exactly the required weights, **even within each individual block**. The same calculation appears in the [normalizer projection lemma in the preprint](https://github.com/openai/math/blob/main/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026/build/sections/group.tex#L81-L147).

The conclusion concerns numerical equality. Equivariance under outer automorphisms, a canonical choice of bijection, and the inductive blockwise condition would be further claims.

## Verification record

Lean 4.33.1 checked [StatementAudit.lean](StatementAudit.lean) with `--trust=0`. The file checks that the original proof endpoints are absent from its imports. The statement and dependencies exported separately from `AWC.WeightClasses` and `StatementAudit` were byte-for-byte identical. Their common SHA-256 is `c7a6bcae43f05099e146c9c592757bae0bece70ffd73df0f6765f9f27fb519da`.

Nanoda 0.4.31 checked **17,150 declarations with no errors** in the separate proof export. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. An inventory of the export also confirms that the four main result theorems from the original project are absent. The declaration count measures the size of the checked dependencies. It does not measure how much of the character theory has been formalised.

See the [verification log](StatementAudit-verification.txt) and [instructions for repeating the check](Nanoda.md).
