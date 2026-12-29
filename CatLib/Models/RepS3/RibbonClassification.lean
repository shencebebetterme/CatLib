/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:09:17 +08:00
-/
module

public import CatLib.Models.RepS3.Centralizer
public import CatLib.FusionCategory.Witt.Positive
public import CatLib.FusionCategory.Finiteness.BraidedClasses
public import CatLib.TensorCategory.Ribbon.EquivalenceTransport
public import CatLib.TensorCategory.TwistScalar.Properties

/-! # Balancings and ribbon equivalences of S₃ categories

The plane is a summand of its own square, so balancing determines its
twist. The remaining two twists are one. Weak integrality supplies a
positive ribbon structure and the scalar calculation shows that even
the balancing is unique.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3
open CategoryTheory MonoidalCategory FusionCenter RibbonStructure
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D]

namespace Marking
variable (Q : Marking C)

/-- The plane twist equals the exchange phase for every balancing,
independently of any compatibility with duality. -/
theorem balancing (t : BraidingTwist C) (i : Fin 3) :
    TensorCategory.twistScalar ℂ t.θ (Q.labels i).rep =
      if i = 2 then (Q.exchangeParameter : ℂ) else 1 := by
  let d := fun a => TensorCategory.twistScalar ℂ t.θ (Q.labels a).rep
  let z := (Q.exchangeParameter : ℂ)
  have app (a : Fin 3) :
      t.θ.hom.app (Q.presentation.basis.X a) = d a • 𝟙 (Q.presentation.basis.X a) := by
    rw [Q.objects]
    exact (TensorCategory.twistScalar_smul_id ℂ t.θ (split_of_isAlgClosed C ℂ _)).symm
  have f (a : Fin 3) : d a = (if a = 2 then z ^ 2 else z) * (d 2 * d 2) := by
    have h : N 2 2 a := (by decide : ∀ a, N 2 2 a) a
    rw [Q.presentation.basis.balancing t.tensor d app h,Q.monodromy h,ite_eq_left ⟨rfl,rfl⟩]
  have nz : d 2 ≠ 0 := TensorCategory.twistScalar_ne_zero ℂ t.θ (split_of_isAlgClosed C ℂ _)
  have hz : z ^ 3 = 1 := Q.exchangeParameter.property
  have e : 1 = z ^ 2 * d 2 := by
    apply mul_right_cancel₀ nz
    rw [one_mul, mul_assoc]
    simpa using f 2
  have w : d 2 = z := by
    calc
      d 2 = z ^ 3 * d 2 := by rw [hz,one_mul]
      _ = z * (z ^ 2 * d 2) := by ring
      _ = z := by rw [← e,mul_one]
  change d i = if i = 2 then z else 1
  split_ifs with h
  · exact h.symm ▸ w
  · rw [f,ite_eq_right h,w,← pow_two,← pow_succ',hz]

theorem twists (r : RibbonStructure C) (i : Fin 3) :
    twistScalar ℂ r (Q.labels i) = if i = 2 then (Q.exchangeParameter : ℂ) else 1 :=
  Q.balancing r.toBraidingTwist i

include Q

/-- A balancing is unique on the whole category, including arbitrary sums. -/
theorem balancing_eq (s t : BraidingTwist C) : s.θ = t.θ := by
  have eq (a : Fin 3) :
      s.θ.hom.app (Q.presentation.basis.X a) = t.θ.hom.app (Q.presentation.basis.X a) := by
    rw [Q.objects]
    have u := split_of_isAlgClosed C ℂ (Q.labels a).rep
    rw [← TensorCategory.twistScalar_smul_id ℂ s.θ u,
      ← TensorCategory.twistScalar_smul_id ℂ t.θ u, Q.balancing, Q.balancing]
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Q.presentation.generates.map_ext (𝟭 C)
  intro a i
  rw [s.θ.hom.naturality i,t.θ.hom.naturality i,eq]

theorem subsingleton_balancing : Subsingleton (BraidingTwist C) := by
  refine ⟨fun s t => ?_⟩
  have e := Q.balancing_eq s t
  cases s
  cases t
  congr

theorem subsingleton_ribbon : Subsingleton (RibbonStructure C) :=
  ⟨fun r s => ext_twist (Q.balancing_eq r.toBraidingTwist s.toBraidingTwist)⟩

theorem exists_positive : ∃ r : RibbonStructure C, PositiveRibbon r := by
  let := SimpleClass.fintype ℂ C
  apply pseudoUnitary_iff_positiveRibbon.mp
  exact IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral ⟨6,by norm_num [Q.dimension]⟩

def ribbon : RibbonStructure C := Q.exists_positive.choose

theorem positive (r : RibbonStructure C) : PositiveRibbon r := by
  rw [Q.subsingleton_ribbon.elim r Q.ribbon]
  exact Q.exists_positive.choose_spec

theorem existsUnique_balancing : ∃! _t : BraidingTwist C, True :=
  ⟨Q.ribbon.toBraidingTwist,True.intro,fun _ _ => Q.subsingleton_balancing.elim _ _⟩

theorem card_ribbon : Nat.card (RibbonStructure C) = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨Q.subsingleton_ribbon,⟨Q.ribbon⟩⟩

theorem not_modular (r : RibbonStructure C) : ¬ r.IsModular ℂ :=
  r.isModular_iff_isMugerNondegenerate.not.mpr Q.degenerate

/-- Every braided equivalence automatically preserves the specified
ribbons on every object. -/
theorem map_twist (E : LinearBraidedEquivalence ℂ C D)
    (r : RibbonStructure C) (s : RibbonStructure D) (X : C) :
    E.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.equiv.functor.obj X) :=
  (pullback_eq_iff E.equiv.functor r s).mp (Q.subsingleton_ribbon.elim _ _) X

theorem ribbon_iff_parameter (R : Marking D) (r : RibbonStructure C) (s : RibbonStructure D) :
    EquivalentOver ℂ r s ↔ Q.exchangeParameter = R.exchangeParameter := by
  rw [← Q.braided_iff_parameter R]
  exact ⟨fun ⟨E,_⟩ => ⟨E⟩, fun ⟨E⟩ => ⟨E,Q.map_twist E r s⟩⟩

end Marking

def modelRibbon (r : Phase) : RibbonStructure (BraidedModel r) := (braidedMarking r).ribbon

theorem ribbon_iff (r s : Phase) :
    EquivalentOver ℂ (modelRibbon r) (modelRibbon s) ↔ r = s := by
  rw [(braidedMarking r).ribbon_iff_parameter (braidedMarking s),exchangeParameter_braidedMarking,
    exchangeParameter_braidedMarking]

theorem Marking.ribbon_iff (Q : Marking C) (r : RibbonStructure C) (z : Phase) :
    EquivalentOver ℂ r (modelRibbon z) ↔ Q.exchangeParameter = z := by
  rw [Q.ribbon_iff_parameter (braidedMarking z),exchangeParameter_braidedMarking]

theorem Marking.existsUnique_ribbon (Q : Marking C) (r : RibbonStructure C) :
    ∃! z : Phase, EquivalentOver ℂ r (modelRibbon z) :=
  ⟨Q.exchangeParameter,(Q.ribbon_iff r _).mpr rfl,fun z h => ((Q.ribbon_iff r z).mp h).symm⟩

end CatLib.RepS3
