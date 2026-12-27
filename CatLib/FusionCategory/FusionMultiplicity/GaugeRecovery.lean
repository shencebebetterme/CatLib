/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:34:05 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Vertex
public import CatLib.FusionCategory.FusionMultiplicity.VertexTransport
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.TensorCategory.Recoupling.Pentagon

/-! # Recovering a gauge from a linear monoidal equivalence

A linear tensor equivalence permutes the simple lines. In a multiplicity-free
category its action on each nonzero vertex space is a scalar. Applying the
functor to an associator expansion then recovers the gauge equation.
-/

@[expose] public section

universe z
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Recoupling
open CategoryTheory MonoidalCategory CatLib.Recoupling

variable {I J k : Type z} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field k]
    {N : Rules I Unit} {P : Rules J Unit} {A : N.Recoupling k} {B : P.Recoupling k}
    (e : A.Space ≌ B.Space)

/-- The simple lines give all isomorphism classes, each exactly once. -/
def lineClasses (A : N.Recoupling k) : I ≃ SimpleClass A.Space :=
  GradedVec.simpleClassEquiv k

/-- The bijection on labels induced by an equivalence of the underlying categories. -/
def labelMap : I ≃ J :=
  A.lineClasses.trans ((SimpleClass.equivOfEquivalence e).trans B.lineClasses.symm)

/-- A choice of identifications `e(L a) ≅ L (r a)` realizing the induced bijection. -/
def labelMapIso (a : I) : e.functor.obj (A.simpleLine a) ≅ B.simpleLine (labelMap e a) := by
  letI : Simple (A.simpleLine a) := GradedVec.simple_line k a
  letI : Simple (B.simpleLine (labelMap e a)) := GradedVec.simple_line k _
  let j := SimpleClass.mapEquivalence e.functor (A.lineClasses a)
  have eq : j = B.lineClasses (labelMap e a) := (B.lineClasses.apply_symm_apply j).symm
  exact (e.functor.mapIso (SimpleClass.repOfIso (A.simpleLine a))).symm ≪≫
    (SimpleClass.mapRepIso e.functor (A.lineClasses a)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep eq) ≪≫ SimpleClass.repOfIso (B.simpleLine (labelMap e a))

variable [e.functor.Monoidal] [e.functor.Linear k]

/-- The induced permutation respects the number of slots in every channel. -/
theorem slots_labelMap (a b c : I) :
    Fintype.card {i : Unit // P.allows (labelMap e a) (labelMap e b) (labelMap e c) i} =
      Fintype.card {i : Unit // N.allows a b c i} := by
  let := e.functor.additive_of_preserves_binary_products
  rw [← P.line_multiplicity (k := k), ← N.line_multiplicity (k := k)]
  exact (fusionMultiplicity_congr k (labelMapIso e a).symm (labelMapIso e b).symm
    (labelMapIso e c).symm).trans (fusionMultiplicity_map k e.functor _ _ _)

/-- In particular `a ⊗ b` contains `c` iff `r a ⊗ r b` contains `r c`. -/
theorem allows_labelMap (a b c : I) :
    P.allows (labelMap e a) (labelMap e b) (labelMap e c) () = N.allows a b c () := by
  have h := slots_labelMap e a b c
  cases ha : N.allows a b c () <;>
    cases hb : P.allows (labelMap e a) (labelMap e b) (labelMap e c) () <;>
    simp_all [Fintype.card_subtype]

/-- Transport acts by a nonzero scalar on each one-dimensional channel.
For the zero channel one may use any unit, here `1`. -/
theorem exists_vertex_scalar (a b c : I) :
    ∃ u : kˣ, mapVertex e.functor (labelMapIso e a) (labelMapIso e b) (labelMapIso e c)
      (A.vertex a b c) = (u : k) • B.vertex (labelMap e a) (labelMap e b) (labelMap e c) := by
  let := e.functor.additive_of_preserves_binary_products
  let r := labelMap e
  by_cases h : N.allows a b c ()
  · have h' : P.allows (r a) (r b) (r c) () := (allows_labelMap e a b c).trans h
    have hr : Module.finrank k (B.simpleLine (r c) ⟶ B.simpleLine (r a) ⊗ B.simpleLine (r b)) = 1 :=
      (P.line_multiplicity (k := k) (r a) (r b) (r c)).trans (by simp [Fintype.card_subtype, h'])
    have hne : B.vertex (r a) (r b) (r c) ≠ 0 := P.vertex_ne_zero k _ _ _ h'
    obtain ⟨u, hu⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hr
      (mapVertex e.functor (labelMapIso e a) (labelMapIso e b) (labelMapIso e c) (A.vertex a b c))
    have hn : u ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hu
      exact mapVertex_ne_zero e.functor (labelMapIso e a) (labelMapIso e b) (labelMapIso e c)
        (show A.vertex a b c ≠ 0 from N.vertex_ne_zero k a b c h) hu.symm
    exact ⟨Units.mk0 u hn, hu.symm⟩
  · have ha : A.vertex a b c = 0 := N.vertex_eq_zero k a b c h
    have hb : B.vertex (r a) (r b) (r c) = 0 :=
      P.vertex_eq_zero k _ _ _ (by rw [show r = labelMap e from rfl, allows_labelMap]; exact h)
    exact ⟨1, by simp [mapVertex, ha, hb, r]⟩

variable {u : I → I → I → kˣ}

/-- The left and right paths acquire the products of their vertex factors.
Comparing the two expansions gives `u_left · F_B = F_A · u_right`. -/
theorem vertex_scalar_equation
    (hu : ∀ a b c, mapVertex e.functor (labelMapIso e a) (labelMapIso e b) (labelMapIso e c)
      (A.vertex a b c) = (u a b c : k) • B.vertex (labelMap e a) (labelMap e b) (labelMap e c))
    (a b c d p q : I) :
    let r := labelMap e
    (u a b p : k) * (u p c d : k) * B.coeff (r a) (r b) (r c) (r d) (r p) (r q) =
      A.coeff a b c d p q * ((u b c q : k) * (u a q d : k)) := by
  let := e.functor.additive_of_preserves_binary_products
  dsimp only
  by_cases hq : N.allows b c q () ∧ N.allows a q d ()
  · have hb := (allows_labelMap e b c q).trans hq.1
    have hd := (allows_labelMap e a q d).trans hq.2
    have h := congrArg (mapTree e.functor (labelMapIso e a) (labelMapIso e b)
      (labelMapIso e c) (labelMapIso e d)) (A.vertex_assoc a b c d p)
    have right (j : I) := mapTree_right e.functor (labelMapIso e a) (labelMapIso e b)
      (labelMapIso e c) (labelMapIso e d) (labelMapIso e j) (A.vertex a j d) (A.vertex b c j)
    rw [mapTree_left _ _ _ _ _ (labelMapIso e p), mapTree_sum] at h
    simp only [right, hu, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, smul_smul] at h
    rw [B.vertex_assoc, ← (labelMap e).sum_comp] at h
    simp only [Finset.smul_sum, smul_smul] at h
    exact B.right_coeff_unique (labelMap e) _ _ _ _ q hb hd
      (fun j => (u a b p : k) * (u p c d : k) *
        B.coeff (labelMap e a) (labelMap e b) (labelMap e c) (labelMap e d) (labelMap e p)
          (labelMap e j))
      (fun j => A.coeff a b c d p j * ((u b c j : k) * (u a j d : k))) h
  · have ha : A.coeff a b c d p q = 0 := by
      by_contra hn
      exact hq (by simpa [rightValid] using (A.supportF _ _ _ _ _ _ hn).2)
    have hb : B.coeff (labelMap e a) (labelMap e b) (labelMap e c) (labelMap e d)
        (labelMap e p) (labelMap e q) = 0 := by
      by_contra hn
      exact hq (by simpa [rightValid, allows_labelMap] using (B.supportF _ _ _ _ _ _ hn).2)
    simp [ha, hb]

/-- Every linear monoidal equivalence of multiplicity-free recoupling
categories induces a relabeling and a gauge. Its vertex scalars enter
inverted because the transported inclusions use the cotensorator. -/
theorem exists_gauge :
    ∃ v : I → I → I → kˣ, ∀ a b c d p q,
      B.coeff (labelMap e a) (labelMap e b) (labelMap e c) (labelMap e d)
        (labelMap e p) (labelMap e q) = gaugeTransform v A.coeff a b c d p q := by
  choose u hu using exists_vertex_scalar e
  refine ⟨u⁻¹, fun a b c d p q => ?_⟩
  have h := vertex_scalar_equation e hu a b c d p q
  dsimp only at h
  apply mul_left_cancel₀ (mul_ne_zero (u a b p).ne_zero (u p c d).ne_zero)
  rw [h, gaugeTransform]
  simp only [Pi.inv_apply, mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

end CatLib.FusionMultiplicity.Rules.Recoupling
