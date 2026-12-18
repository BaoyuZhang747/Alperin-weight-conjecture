import AWC.Statement
import AWC.StatementChecks
import AWC.NormalP

/-!
# Checking the formulation of the blockwise Alperin weight conjecture

The endpoint is AWC.StatementAudit.conjecture_iff_pairs. It compares
the sum in AWC.Statement with simultaneous conjugacy classes of pairs
using the modular formulation in G. R. Robinson, "Alperin conjecture",
Encyclopedia of Mathematics. The proof does not use either side of
the conjecture as a theorem.

Run from the Alperin project with
lake env lean --trust=0 StatementAudit.lean
-/

open Lean in
run_cmd do
  let env ← getEnv
  for name in [`AWC.blockwise, `AWC.alperin_weight_conjecture] do
    if env.contains name then throwError "Unexpected imported theorem {name}"
  logInfo "The two Alperin proof endpoints are absent from the imports."

/-! ## Primitive central idempotents -/

namespace AWC.StatementAudit

variable {k G : Type*} [Field k] [Group G]

/-- In the commutative center, orthogonality is expressed by a single zero product. -/
theorem primitive_iff (b : BlockCenter k G) :
    IsBlock b ↔ IsIdempotentElem b ∧ b ≠ 0 ∧
      ¬ ∃ e f : BlockCenter k G, IsIdempotentElem e ∧ IsIdempotentElem f ∧
        e ≠ 0 ∧ f ≠ 0 ∧ e * f = 0 ∧ b = e + f := by
  constructor
  · intro hb
    refine ⟨hb.idem, hb.ne_zero, ?_⟩
    rintro ⟨e, f, he, _, he0, hf0, hef, rfl⟩
    have h := hb.primitive e he (by rw [mul_add, he.eq, hef, add_zero])
    apply hf0
    apply add_left_cancel (a := e)
    rw [add_zero]
    exact (h.resolve_left he0).symm
  · rintro ⟨hb, hb0, h⟩
    refine ⟨hb, hb0, fun e he heb => ?_⟩
    by_cases he0 : e = 0
    · exact Or.inl he0
    right
    by_contra hne
    refine h ⟨e, b - e, he, ?_, he0, sub_ne_zero.mpr (Ne.symm hne), ?_, ?_⟩
    · change (b - e) * (b - e) = b - e
      erw [sub_mul, mul_sub, mul_sub, hb.eq, mul_comm b e, heb, he.eq, sub_self, sub_zero]
      rfl
    · erw [mul_sub, heb, he.eq, sub_self]
    · rw [add_comm, sub_add_cancel]

end AWC.StatementAudit

/-!
# Comparing the block tests

Use the Brauer coefficient formula on a normalizer module inflated
from the quotient. This file does not import the conjecture's proof.
-/

noncomputable section
namespace AWC.StatementAudit
open MonoidAlgebra Subgroup
open scoped Classical

universe u v

variable {p : ℕ} {G : Type u} [Group G] {k : Type v} [Field k]

theorem nonzero_iff_selects {A : Type*} [Ring A] [Algebra k A]
    (a : Subalgebra.center k A) (ha : IsIdempotentElem a) (s : SimpleClass A) :
    (∃ v : s.V, a.val • v ≠ 0) ↔ Selects a.val s.V := by
  have hid : IsIdempotentElem a.val := congrArg Subtype.val ha.eq
  constructor
  · rintro ⟨v,hv⟩
    exact (Selects.or_zero (M := s.V) hid (Subalgebra.mem_center_iff.mp a.property)).resolve_right
      (fun h => hv (h v))
  · intro h
    have := IsSimpleModule.nontrivial A s.V
    obtain ⟨v,hv⟩ := exists_ne (0 : s.V)
    exact ⟨v,by rw [h v]; exact hv⟩

/-- Action on the inflated module along the quotient N → N/Q. -/
def inflated (Q : PSub p G) (s : SimpleClass (MonoidAlgebra k (NormalizerQuotient Q.val)))
    (z : MonoidAlgebra k (normalizer (Q.val : Set G))) (v : s.V) : s.V :=
  let π := QuotientGroup.mk' (Q.val.subgroupOf (normalizer (Q.val : Set G)))
  letI := Module.compHom s.V (mapDomainAlgHom k k π).toRingHom
  z • v

variable [Finite G]

/-- The terms of b on C_G(Q), regarded as an element of k[N_G(Q)]. -/
def brauerTerms (b : BlockCenter k G) (Q : PSub p G) :
    MonoidAlgebra k (normalizer (Q.val : Set G)) :=
  ofCoeff <| Finsupp.equivFunOnFinite.symm fun g : normalizer (Q.val : Set G) =>
    if g.val ∈ centralizer (Q.val : Set G) then b.val.coeff g.val else 0

/-- Non-annihilation of the inflated simple module by the Brauer image. -/
def assigned (b : BlockCenter k G) (Q : PSub p G)
    (s : SimpleClass (MonoidAlgebra k (NormalizerQuotient Q.val))) : Prop :=
  ∃ v : s.V, inflated Q s (brauerTerms b Q) v ≠ 0

abbrev Local (b : BlockCenter k G) (Q : PSub p G) :=
  {s : SimpleClass (MonoidAlgebra k (NormalizerQuotient Q.val)) //
    Module.Projective (MonoidAlgebra k (NormalizerQuotient Q.val)) s.V ∧ assigned b Q s}

variable [Fact p.Prime] [CharP k p]

theorem assigned_iff (b : BlockCenter k G) (hb : IsBlock b)
    (Q : PSub p G) (s : SimpleClass (MonoidAlgebra k (NormalizerQuotient Q.val))) :
    assigned b Q s ↔ Selects (brauerQuotient k Q.val Q.property b).val s.V := by
  have hid : IsIdempotentElem (brauerQuotient k Q.val Q.property b) := by
    unfold IsIdempotentElem
    rw [← map_mul,hb.idem.eq]
  exact nonzero_iff_selects _ hid s

/-- The coefficient restriction in the central-character version of block
induction has exactly the same action on every inflated quotient module. -/
theorem restriction_action (b : BlockCenter k G) (Q : PSub p G)
    (s : SimpleClass (MonoidAlgebra k (NormalizerQuotient Q.val))) (v : s.V) :
    inflated Q s (comapDomain (normalizer (Q.val : Set G)).subtype
      Subtype.coe_injective b.val) v =
    inflated Q s (brauerTerms b Q) v := by
  change (mapDomainAlgHom k k (QuotientGroup.mk'
    (Q.val.subgroupOf (normalizer (Q.val : Set G)))) (comapDomain (normalizer (Q.val : Set G)).subtype Subtype.coe_injective b.val)) • v =
    (brauerQuotient k Q.val Q.property b).val • v
  rw [brauerQuotient_eq_restriction]

theorem card_local (b : BlockCenter k G) (hb : IsBlock b) (Q : PSub p G) :
    Nat.card (Local b Q) = localCount b Q := by
  unfold Local localCount projectiveCount
  simp only [assigned_iff b hb, and_comm]

end AWC.StatementAudit

end

/-! # Conjugation on the simple classes of normalizer quotients -/

noncomputable section
namespace AWC.StatementAudit
universe u v
open MonoidAlgebra Subgroup

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Two successive changes of ring carry a module to the same isomorphism
class as a single change by the composite. -/
theorem transport_trans {A B C : Type*} [Ring A] [Ring B] [Ring C]
    (e : A ≃+* B) (d : B ≃+* C) (c : SimpleClass A) :
    SimpleClass.transport d (SimpleClass.transport e c) =
      SimpleClass.transport (e.trans d) c := by
  let f := SimpleClass.transportEquiv e c
  let g := SimpleClass.transportEquiv d (SimpleClass.transport e c)
  refine SimpleClass.unique_transport (e.trans d) c _ _
    { f.toAddEquiv.trans g.toAddEquiv with map_smul' := ?_ }
    (SimpleClass.transportEquiv (e.trans d) c)
  intro a x
  change g (f (a • x)) = d (e a) • g (f x)
  rw [show f (a • x) = e a • f x from f.map_smulₛₗ _ _]
  exact g.map_smulₛₗ _ _

variable (k : Type v) [Field k] {G : Type u} [Group G]

/-- Conjugation by a group element induces a ring map between the group
algebras of the associated normalizer quotients. -/
def conjugator {Q R : Subgroup G} (g : G) (h : Q.map (MulAut.conj g).toMonoidHom = R) :
    MonoidAlgebra k (NormalizerQuotient Q) ≃+* MonoidAlgebra k (NormalizerQuotient R) :=
  mapDomainRingEquiv k (normalizerQuotientEquiv (MulAut.conj g) h)

private theorem inner_mul (u : G) (a : MonoidAlgebra k G) :
    mapDomainRingEquiv k (MulAut.conj u) a * of k G u = of k G u * a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero,zero_mul,mul_zero]
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | single x r =>
    rw [mapDomainRingEquiv_single, of_apply, single_mul_single, single_mul_single,
      MulAut.conj_apply, inv_mul_cancel_right, mul_one, one_mul]

/-- Twisting by an inner automorphism acts trivially on classes. Multiplication
by the conjugating element gives the required semilinear equivalence. -/
theorem transport_inner (u : G) (c : SimpleClass (MonoidAlgebra k G)) :
    SimpleClass.transport (mapDomainRingEquiv k (MulAut.conj u)) c = c := by
  refine SimpleClass.unique_transport _ c _ _ (SimpleClass.transportEquiv _ c)
    { toFun := fun x => of k G u • x
      invFun := fun x => of k G u⁻¹ • x
      left_inv := fun x => by simp only [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      right_inv := fun x => by simp only [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
      map_add' := fun x y => smul_add _ x y
      map_smul' := ?_ }
  intro a x
  change of k G u • a • x = mapDomainRingEquiv k (MulAut.conj u) a • of k G u • x
  rw [← mul_smul, ← mul_smul, inner_mul]

variable {Q R S : Subgroup G}

/-- The stabilizer of a subgroup acts trivially on the simple module classes
of its normalizer quotient. -/
theorem transport_self (g : G) (h : Q.map (MulAut.conj g).toMonoidHom = Q)
    (c : SimpleClass (MonoidAlgebra k (NormalizerQuotient Q))) :
    SimpleClass.transport (conjugator k g h) c = c := by
  let u : normalizer (Q : Set G) := ⟨g, mem_normalizer_iff_map_conj_eq.mpr h⟩
  have he : normalizerQuotientEquiv (MulAut.conj g) h =
      MulAut.conj (QuotientGroup.mk u : NormalizerQuotient Q) := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [normalizerQuotientEquiv_mk, MulAut.conj_apply]
    rfl
  rw [conjugator, he, transport_inner]

/-- Conjugating twice is conjugating by the product in the order of
composition. -/
theorem transport_comp (f g : G) (hf : R.map (MulAut.conj f).toMonoidHom = S)
    (hg : Q.map (MulAut.conj g).toMonoidHom = R)
    (hfg : Q.map (MulAut.conj (f * g)).toMonoidHom = S)
    (c : SimpleClass (MonoidAlgebra k (NormalizerQuotient Q))) :
    SimpleClass.transport (conjugator k f hf) (SimpleClass.transport (conjugator k g hg) c) =
      SimpleClass.transport (conjugator k (f * g) hfg) c := by
  have he : (normalizerQuotientEquiv (MulAut.conj g) hg).trans
      (normalizerQuotientEquiv (MulAut.conj f) hf) =
      normalizerQuotientEquiv (MulAut.conj (f * g)) hfg := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [MulEquiv.trans_apply, normalizerQuotientEquiv_mk, normalizerQuotientEquiv_mk,
      normalizerQuotientEquiv_mk]
    apply congrArg QuotientGroup.mk
    apply Subtype.ext
    simp only [normalizerEquiv_val, MulAut.conj_apply, mul_inv_rev, mul_assoc]
  rw [transport_trans, conjugator, conjugator, conjugator, ← mapDomainRingEquiv_trans, he]

end AWC.StatementAudit

end

/-!
# Simultaneous conjugacy of pairs

Form the weight pairs before taking conjugacy classes. The subgroup
stabilizer acts trivially on module isomorphism classes. Thus taking
one representative per subgroup orbit counts each orbit of pairs once.
-/

noncomputable section
open scoped Classical Pointwise
namespace AWC.StatementAudit

universe u v
variable {p : ℕ} {G : Type u} [Group G] {k : Type v} [Field k] [Finite G]
    {b : BlockCenter k G}

abbrev Pair (p : ℕ) (b : BlockCenter k G) :=
  Σ Q : PSub p G, Local b Q

def Related (x y : Pair p b) : Prop :=
  ∃ (g : G) (h : x.1.val.map (MulAut.conj g).toMonoidHom = y.1.val),
    SimpleClass.transport (conjugator k g h) x.2.val = y.2.val

omit [Finite G] in
private theorem conjugate_one (Q : Subgroup G) :
    Q.map (MulAut.conj (1 : G)).toMonoidHom = Q := by
  change ConjAct.toConjAct (1 : G) • Q = Q
  simp

omit [Finite G] in
private theorem conjugate_inv {g : G} {Q R : Subgroup G}
    (h : Q.map (MulAut.conj g).toMonoidHom = R) :
    R.map (MulAut.conj g⁻¹).toMonoidHom = Q := by
  change ConjAct.toConjAct g • Q = R at h
  change ConjAct.toConjAct g⁻¹ • R = Q
  rw [← h,map_inv,inv_smul_smul]

omit [Finite G] in
private theorem conjugate_mul {g f : G} {Q R S : Subgroup G}
    (hg : Q.map (MulAut.conj g).toMonoidHom = R)
    (hf : R.map (MulAut.conj f).toMonoidHom = S) :
    Q.map (MulAut.conj (f * g)).toMonoidHom = S := by
  change ConjAct.toConjAct g • Q = R at hg
  change ConjAct.toConjAct f • R = S at hf
  change ConjAct.toConjAct (f * g) • Q = S
  rw [map_mul,mul_smul,hg,hf]

def pairSetoid (p : ℕ) (b : BlockCenter k G) : Setoid (Pair p b) where
  r := Related
  iseqv := by
    constructor
    · exact fun x => ⟨1,conjugate_one x.1.val,transport_self k 1 _ x.2.val⟩
    · rintro x y ⟨g,hg,he⟩
      refine ⟨g⁻¹,conjugate_inv hg,?_⟩
      rw [← he,transport_comp k _ _ _ _ (conjugate_mul hg (conjugate_inv hg)),transport_self]
    · rintro x y z ⟨g,hg,he⟩ ⟨f,hf,hd⟩
      refine ⟨f * g,conjugate_mul hg hf,?_⟩
      rw [← transport_comp k f g hf hg,he,hd]

abbrev WeightOrbits (p : ℕ) (b : BlockCenter k G) := Quotient (pairSetoid p b)

def rep (c : PClass p G) : PSub p G := Quotient.out (s := pConj p G) c

abbrev Representatives (p : ℕ) (b : BlockCenter k G) :=
  Σ c : PClass p G, Local b (rep c)

def toOrbit (w : Representatives p b) : WeightOrbits p b :=
  Quotient.mk _ ⟨rep w.1, w.2⟩

theorem toOrbit_injective : Function.Injective (toOrbit (p := p) (b := b)) := by
  rintro ⟨c,s⟩ ⟨d,t⟩ h
  obtain ⟨g,hg,he⟩ := Quotient.exact (s := pairSetoid p b) h
  change (rep c).val.map (MulAut.conj g).toMonoidHom = (rep d).val at hg
  have hdc : d = c := by
    have hq : Quotient.mk (pConj p G) (rep d) = Quotient.mk (pConj p G) (rep c) :=
      Quotient.sound ⟨ConjAct.toConjAct g,hg⟩
    simpa only [rep,Quotient.out_eq] using hq
  subst d
  have eq : s = t := Subtype.ext ((transport_self k g hg s.val).symm.trans he)
  rw [eq]

variable [Fact p.Prime] [CharP k p]

theorem conjugate_local (hb : IsBlock b) {Q R : PSub p G} (s : Local b Q)
    (g : G) (h : Q.val.map (MulAut.conj g).toMonoidHom = R.val) :
    ∃ t : Local b R, SimpleClass.transport (conjugator k g h) s.val = t.val := by
  let f := conjugator k g h
  refine ⟨⟨SimpleClass.transport f s.val,
    (SimpleClass.projective_transport f _).mp s.property.1, ?_⟩, rfl⟩
  apply (assigned_iff b hb R _).mpr
  have he : f (brauerQuotient k Q.val Q.property b).val =
      (brauerQuotient k R.val R.property b).val :=
    brauerQuotient_conj g h Q.property R.property b
  rw [← he]
  exact (SimpleClass.selects_transport f s.val _).mp ((assigned_iff b hb Q s.val).mp s.property.2)

set_option maxHeartbeats 650000 in
theorem toOrbit_surjective (hb : IsBlock b) :
    Function.Surjective (toOrbit (p := p) (b := b)) := by
  intro y
  induction y using Quotient.inductionOn with
  | h w =>
    let c := Quotient.mk (pConj p G) w.1
    have h : (pConj p G).r (rep c) w.1 := Quotient.exact (Quotient.out_eq (s := pConj p G) c)
    obtain ⟨g,hg⟩ := (show (rep c).val ∈ MulAction.orbit (ConjAct G) w.1.val from h)
    obtain ⟨t,ht⟩ := conjugate_local hb (R := rep c) w.2 (ConjAct.ofConjAct g) hg
    refine ⟨⟨c,t⟩, Eq.symm (Quotient.sound (s := pairSetoid p b) ?_)⟩
    change Related w ⟨rep c, t⟩
    exact ⟨ConjAct.ofConjAct g, hg, ht⟩

def orbitEquiv (p : ℕ) [Fact p.Prime] [CharP k p] (hb : IsBlock b) :
    Representatives p b ≃ WeightOrbits p b :=
  Equiv.ofBijective toOrbit ⟨toOrbit_injective, toOrbit_surjective hb⟩

theorem card_orbits (p : ℕ) [Fact p.Prime] [CharP k p] (hb : IsBlock b) :
    Nat.card (WeightOrbits p b) = weightCount p b := by
  let _ := Fintype.ofFinite (PClass p G)
  rw [← Nat.card_congr (orbitEquiv p hb)]
  unfold Representatives weightCount
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [card_local b hb]
  exact congrArg (weightSummand b) (Quotient.out_eq (s := pConj p G) c)

end AWC.StatementAudit

end

/-!
# Restriction of the weight sum to radical subgroups

The equivalence with the radical-subgroup formulation is independent
of the blockwise conjecture. A projective simple module precludes any
nontrivial normal p-subgroup of its acting group.
-/

noncomputable section
open scoped Classical Pointwise
open Subgroup

namespace AWC

universe u v w

variable {G : Type u} [Group G] {p : ℕ}

/-- The p-core is the join of all normal p-subgroups. -/
def pCore (p : ℕ) (H : Type*) [Group H] : Subgroup H :=
  sSup {P : Subgroup H | P.Normal ∧ IsPGroup p P}

/-- For finite groups this join is itself a normal p-subgroup. -/
theorem pCore_isGreatest [Finite G] :
    IsGreatest {P : Subgroup G | P.Normal ∧ IsPGroup p P} (pCore p G) := by
  let S := {P : Subgroup G | P.Normal ∧ IsPGroup p P}
  refine ⟨?_,fun _ h => le_sSup h⟩
  change (sSup S).Normal ∧ IsPGroup p (sSup S : Subgroup G)
  refine Set.Finite.induction_on_subset (motive := fun (T : Set (Subgroup G)) _ =>
    (sSup T).Normal ∧ IsPGroup p (sSup T : Subgroup G)) S (Set.toFinite S) ?_ ?_
  · rw [sSup_empty]
    exact ⟨inferInstance,IsPGroup.of_bot⟩
  · rintro P T ⟨hn,hp⟩ _ _ ⟨hn',hp'⟩
    rw [sSup_insert]
    exact ⟨inferInstance,hp.to_sup_of_normal_right hp'⟩

/-- The normalizer quotient of a radical p-subgroup has trivial p-core. -/
def Radical (Q : PSub p G) : Prop :=
  ∀ R : Subgroup (NormalizerQuotient Q.val), R.Normal → IsPGroup p R → R = ⊥

theorem radical_iff_quotient_pCore (Q : PSub p G) :
    Radical Q ↔ pCore p (NormalizerQuotient Q.val) = ⊥ := by
  constructor
  · intro h
    exact bot_unique (sSup_le fun R hR => (h R hR.1 hR.2).le)
  · intro h R hN hP
    apply bot_unique
    exact (show R ≤ pCore p _ from le_sSup ⟨hN,hP⟩).trans h.le

/-- Equivalently Q is the largest normal p-subgroup of its normalizer. -/
theorem radical_iff_eq_pCore (Q : PSub p G) :
    Radical Q ↔ Q.val.subgroupOf (normalizer (Q.val : Set G)) = pCore p (normalizer (Q.val : Set G)) := by
  let N := normalizer (Q.val : Set G)
  let P := Q.val.subgroupOf N
  let π := QuotientGroup.mk' P
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
  have hker : π.ker = P := QuotientGroup.ker_mk' P
  have hp : IsPGroup p P := Q.property.comap_subtype
  change Radical Q ↔ P = pCore p N
  constructor
  · intro h
    refine le_antisymm (le_sSup ⟨inferInstance,hp⟩) (sSup_le ?_)
    rintro R ⟨hn,hr⟩
    rw [← hker,← Subgroup.map_eq_bot_iff]
    exact h _ (hn.map π hπ) (hr.map π)
  · intro h R hn hr
    have hpre : IsPGroup p (R.comap π) :=
      hr.comap_of_ker_isPGroup π (hker.symm ▸ hp)
    have hl : R.comap π ≤ pCore p N := le_sSup ⟨hn.comap π,hpre⟩
    have hz : (R.comap π).map π = ⊥ :=
      (Subgroup.map_eq_bot_iff _).mpr (hl.trans (h.symm.trans hker.symm).le)
    exact (map_comap_eq_self_of_surjective hπ R).symm.trans hz

theorem Radical.of_equiv {Q R : PSub p G} (h : Radical Q)
    (e : NormalizerQuotient Q.val ≃* NormalizerQuotient R.val) : Radical R := by
  intro L hn hp
  have he := h (L.comap e.toMonoidHom) (hn.comap e.toMonoidHom)
    (hp.comap_of_injective e.toMonoidHom e.injective)
  rw [← map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective L,he,Subgroup.map_bot]

theorem radical_conj {Q R : PSub p G} (h : (pConj p G).r Q R) :
    Radical Q ↔ Radical R := by
  obtain ⟨g,hg⟩ := (show Q.val ∈ MulAction.orbit (ConjAct G) R.val from h)
  let e := normalizerQuotientEquiv (MulAut.conj (ConjAct.ofConjAct g))
    (Q := R.val) (R := Q.val) hg
  exact ⟨fun h => h.of_equiv e.symm,fun h => h.of_equiv e⟩

def RadicalClass : PClass p G → Prop :=
  Quotient.lift Radical (fun _ _ h => propext (radical_conj h))

@[simp] theorem radicalClass_mk (Q : PSub p G) :
    RadicalClass (Quotient.mk (pConj p G) Q) ↔ Radical Q := Iff.rfl

variable {k : Type v} [Field k] [Finite G] [Fact p.Prime] [CharP k p]

theorem radical_of_projective_simple (Q : PSub p G)
    (V : Type w) [AddCommGroup V] [Module (MonoidAlgebra k (NormalizerQuotient Q.val)) V]
    [IsSimpleModule (MonoidAlgebra k (NormalizerQuotient Q.val)) V]
    [hV : Module.Projective (MonoidAlgebra k (NormalizerQuotient Q.val)) V] :
    Radical Q := by
  intro R hn hr
  exact by_contra fun h => normalP_not_projective (k := k) (V := V) R hr h hV

theorem pCore_eq_of_projective_simple (Q : PSub p G)
    (V : Type w) [AddCommGroup V] [Module (MonoidAlgebra k (NormalizerQuotient Q.val)) V]
    [IsSimpleModule (MonoidAlgebra k (NormalizerQuotient Q.val)) V]
    [Module.Projective (MonoidAlgebra k (NormalizerQuotient Q.val)) V] :
    pCore p (normalizer (Q.val : Set G)) = Q.val.subgroupOf (normalizer (Q.val : Set G)) :=
  ((radical_iff_eq_pCore Q).mp (radical_of_projective_simple (k := k) Q V)).symm

theorem localCount_eq_zero_of_not_radical (b : BlockCenter k G)
    (Q : PSub p G) (h : ¬ Radical Q) : localCount b Q = 0 := by
  unfold Radical at h
  push Not at h
  obtain ⟨R,hn,hp,hne⟩ := h
  exact projectiveCount_eq_zero_of_normalP R hp hne _

theorem weightSummand_eq_zero_of_not_radical (b : BlockCenter k G)
    (c : PClass p G) (h : ¬ RadicalClass c) : weightSummand b c = 0 := by
  induction c using Quotient.inductionOn with
  | _ Q => exact localCount_eq_zero_of_not_radical b Q h

/-- Summing over radical classes gives exactly the original weight count. -/
theorem weightCount_eq_sum_radical (b : BlockCenter k G) :
    weightCount p b = (letI := Fintype.ofFinite (PClass p G)
      ∑ c : PClass p G with RadicalClass c, weightSummand b c) := by
  unfold weightCount
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro c hc h
  exact weightSummand_eq_zero_of_not_radical b c
    (fun hr => h (Finset.mem_filter.mpr ⟨hc,hr⟩))

/-- The restriction to radical subgroups neither strengthens nor
weakens the modular blockwise statement. -/
theorem blockwise_iff_radical :
    Blockwise p k G ↔ ∀ b : BlockCenter k G, IsBlock b →
      simpleCount b.val = (letI := Fintype.ofFinite (PClass p G)
        ∑ c : PClass p G with RadicalClass c, weightSummand b c) := by
  unfold Blockwise
  simp only [weightCount_eq_sum_radical]

end AWC

end

/-!
# Equivalence to the modular conjecture stated using pairs

The two counts are compared separately. No theorem asserting the
conjecture is imported. The variables for the local weights range over
actual subgroups before taking simultaneous conjugacy classes.
-/

noncomputable section
namespace AWC.StatementAudit

universe u v

variable {G : Type u} [Group G] {k : Type v} [Field k]

/-- A block idempotent cannot split as a sum of two nonzero orthogonal
central idempotents. -/
def IndecomposableBlock (b : BlockCenter k G) : Prop :=
  IsIdempotentElem b ∧ b ≠ 0 ∧
    ¬ ∃ e f : BlockCenter k G, IsIdempotentElem e ∧ IsIdempotentElem f ∧
      e ≠ 0 ∧ f ≠ 0 ∧ e * f = 0 ∧ b = e + f

/-- The isomorphism classes of simple modules not killed by b. -/
abbrev Simples (b : BlockCenter k G) :=
  {s : SimpleClass (MonoidAlgebra k G) // ∃ v : s.V, b.val • v ≠ 0}

theorem card_simples (b : BlockCenter k G) (hb : IsIdempotentElem b) :
    Nat.card (Simples b) = simpleCount b.val := by
  unfold Simples simpleCount
  simp only [nonzero_iff_selects b hb]

/-- The modular statement in terms of weight pairs, with the block
condition given by non-annihilation on the inflated module. -/
def PairForm (p : ℕ) (k : Type v) [Field k] (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ b : BlockCenter k G, IndecomposableBlock b →
    Nat.card (Simples b) = Nat.card (WeightOrbits p b)

theorem blockwise_iff_pairs (p : ℕ) [Fact p.Prime] [CharP k p] [Finite G] :
    Blockwise p k G ↔ PairForm p k G := by
  constructor
  · intro h b hb
    have hb' := (primitive_iff b).mpr hb
    rw [card_simples b hb'.idem, card_orbits p hb']
    exact h b hb'
  · intro h b hb
    rw [← card_simples b hb.idem, ← card_orbits p hb]
    exact h b ((primitive_iff b).mp hb)

theorem conjecture_iff_pairs :
    AlperinWeightConjecture.{u,v} ↔
      ∀ (p : ℕ) [Fact p.Prime] (K : Type v) [Field K] [IsAlgClosed K] [CharP K p]
        (H : Type u) [Group H] [Finite H], PairForm p K H := by
  constructor
  · intro h p _ K _ _ _ H _ _
    exact (blockwise_iff_pairs p).mp (h p K H)
  · intro h p _ K _ _ _ H _ _
    exact (blockwise_iff_pairs p).mpr (h p K H)

variable [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem weight_orbits_finite (b : BlockCenter k G) (hb : IsBlock b) :
    Finite (WeightOrbits p b) :=
  Finite.of_equiv _ (orbitEquiv p hb)

end AWC.StatementAudit

end

#print axioms AWC.StatementAudit.primitive_iff
#print axioms AWC.StatementAudit.transport_self
#print axioms AWC.StatementAudit.transport_comp
#print AWC.StatementAudit.PairForm
#print AWC.StatementAudit.Related
#print AWC.StatementAudit.assigned
#check AWC.StatementAudit.conjecture_iff_pairs
#print axioms AWC.StatementAudit.conjecture_iff_pairs
#print axioms AWC.StatementAudit.weight_orbits_finite
#print axioms AWC.StatementAudit.restriction_action
#print axioms AWC.StatementAudit.assigned_iff
#print axioms AWC.StatementAudit.card_orbits
#print axioms AWC.SimpleClass.existsUnique
#print axioms AWC.pCore_eq_of_projective_simple
#print axioms AWC.blockwise_iff_radical
