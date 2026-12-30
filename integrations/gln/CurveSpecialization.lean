/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:40:44 +08:00
-/
import integrations.gln.InertiaRelations
import integrations.gln.FinitePlaces
import CatLib.FusionCategory.Frobenius.ResidueDegrees
import AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.CuspForms

/-! # Pullback from the affine open to arbitrary curves

There are only finitely many exceptional places. The residue of
the point in the normalization identifies the ordinary Frobenius
classes. At an exceptional place we still know the absolute degree,
by the action on algebraic constants.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Affine Affine.NormalExtension
open Set Filter PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Classical
namespace CurveMap
variable {J k F K A U : Type} [Field k] [Field F] [Field K] [Algebra F K]
  [Group A] [TopologicalSpace A] [Group U]
  {M : NormalExtension (MvPolynomial J k)} {D : MvPolynomial J k}
  {π : M.G →* A} {j : A →* U} {x : MvPolynomial J k →+* K}
  {t r p ℓ : ℕ} {v : P F K} {w : ValuationSubring (Cl K)}

def Good (D : MvPolynomial J k) (x : MvPolynomial J k →+* K) (v : P F K) : Prop :=
  (∀ a, x a ∈ v.val) ∧ v.val.valuation (x D) = 1

theorem good_cofinite [Finite J] [Finite k] [Finite F] (global : B.IsFunField F K)
    (nz : x D ≠ 0) : ∀ᶠ v : P F K in cofinite, Good D x v := by
  have b := FunctionFieldLFunctionRoots.base_holds _ _ global
  have units : ∀ᶠ v : P F K in cofinite, v.val.valuation (x D) = 1 :=
    eventually_cofinite.mpr (ConstantExtensionBaseChange.finite_places_valuation_ne_one₂ b nz)
  have coord : ∀ᶠ v : P F K in cofinite, ∀ i, x (MvPolynomial.X i) ∈ v.val :=
    eventually_all.mpr fun _ => ConstantExtensionBaseChange.affineSimpleCoord_in b _
  filter_upwards [units,coord] with v h u
  refine ⟨fun a => ?_,h⟩
  induction a using MvPolynomial.induction_on with
  | C a => exact valuation_mem (x.comp MvPolynomial.C) v.val a
  | add a b ha hb => rw [x.map_add a b]; exact add_mem ha hb
  | mul_X a i ha => rw [x.map_mul a (MvPolynomial.X i)]; exact mul_mem ha (u i)

variable (T : Specialization π x (Cl K))

theorem regular (h : Good D x v) (e : below w = v.val) (a) :
    algebraMap K _ (x a) ∈ w := by
  change x a ∈ below w
  rw [e]
  exact h.1 a

theorem nonzero (h : Good D x v) (e : below w = v.val) :
    T.reduce w (regular h e) (algebraMap _ _ D) ≠ 0 := by
  rw [Ne,T.reduce_eq_zero,T.above,
    ← FunctionFieldLFunctionRoots₂.valuation_comap_algebraMap_lt_one_iff₂]
  change ¬ (below w).valuation (x D) < 1
  rw [e,h.2]
  exact lt_irrefl _

theorem unramified (u : M.Unramified D π) (h : Good D x v) :
    (places F K).Unramified T.map v := by
  rintro g ⟨w,e,hg⟩
  exact T.inertia w (regular h e) u (nonzero T h e) g hg.2

theorem orders [Finite F] (global : B.IsFunField F K) (nz : x D ≠ 0)
    (o : M.CurveOrders D (j.comp π) r) (v : P F K)
    (g : GK K) (hg : g ∈ (places F K).inertia v) :
    j (T.map (g^r)) = 1 := by
  obtain ⟨w,e,hg⟩ := hg
  obtain ⟨b,q,hb⟩ := T.lift g
  rw [map_pow,← q,← map_pow]
  exact o b ⟨K,inferInstance,⟨F,inferInstance,inferInstance,inferInstance,global⟩,x,T.point,
    w,g,nz,T.above,fun h => v.2.2 (e.symm.trans h),hg.1,hg.2,hb⟩

variable [Finite k] [Finite F] [Fact t.Prime] [CharP k t]
  {d : ℕ+} (global : B.IsFunField F K) (size : Nat.card F = Nat.card k ^ d.val)

omit [Field k] [Finite k] in
include global size in
theorem absolute_degree (e : below w = v.val) :
    Nat.card (IsLocalRing.ResidueField (below w)) = Nat.card k ^ (d.val * v.deg) := by
  rw [e,(FunctionFieldLFunctionRoots.base_holds _ _ global).2.2.2.2.2.2.1 v |>.2,size,pow_mul]

include global size in
theorem occurs {g : GK K} (h : Good D x v) (e : below w = v.val)
    (fr : FrobAt g w) :
    ∃ (m : ℕ+) (b : M.G), M.Occurs D t m b ∧ π b = T.map g := by
  have pos := (FunctionFieldLFunctionRoots.base_holds _ _ global).2.2.2.2.2.2.1 v
  obtain ⟨b,q,hb⟩ := T.lift g
  refine ⟨⟨_,Nat.mul_pos d.pos pos.1⟩,b,occurs_of_residue t _ (nonzero T h e) ?_,q⟩
  have a := T.frob_reduce w (regular h e) hb fr.2
  rwa [absolute_degree global size e] at a

include global size in
theorem degree (C : NormalExtension.Constants M k) (a : A →* ProInt) (deg : ∀ z, a (π z) = C.degree z)
    (e : below w = v.val) {g : GK K} (fr : FrobAt g w) :
    a (T.map g) = External.Companion.frobenius ^ (d.val * v.deg) := by
  obtain ⟨b,q,hb⟩ := T.lift g
  rw [← q,deg]
  apply C.degree_of_residue T.point w
  intro s hs
  rw [hb,← absolute_degree global size e]
  exact fr.2 _ hs

end CurveMap

open Lean in
run_cmd do
  for name in [``CurveMap.good_cofinite, ``CurveMap.unramified, ``CurveMap.orders,
      ``CurveMap.occurs, ``CurveMap.degree] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
