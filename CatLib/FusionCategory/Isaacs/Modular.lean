/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:36:13 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.ModularRows

/-! # Modular categories are strongly Isaacs

Etingof, Nikshych and Ostrik, Theorem 5.7(ii). We compute the
normalized joint moment in terms of an actual unit multiplicity.
No positivity assumption on the ribbon dimensions is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCharacter
open CategoryTheory MonoidalCategory FusionCenter InducedUnit GrothendieckRing
open scoped Classical ComplexOrder
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "K" => GrothendieckRing C
local notation "I" => SimpleClass C

variable {J : Type*}

def orderedProduct (b : J → I) (l : List J) : C :=
  l.foldr (fun j Y => (b j).rep ⊗ Y) (𝟙_ C)

omit [Fintype (SimpleClass C)] in
theorem orderedProduct_apply (χ : K →+* ℂ) (b : J → I) (l : List J) :
    χ (of (orderedProduct b l)) = (l.map fun j => χ (of (b j).rep)).prod := by
  induction l with
  | nil => exact (congrArg χ of_unit).trans (map_one χ)
  | cons j t ih =>
    change χ (of ((b j).rep ⊗ orderedProduct b t)) = _
    rw [of_tensor,map_mul,ih,List.map_cons,List.prod_cons]

variable [BraidedCategory C] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "P" => r.toBraidingTwist.toPivotal
local notation "H" => hopfLinkCharacter r
local notation "d" => ribbonSimpleDimension r
include hm

theorem modular_invariant [Fintype J] (b : J → I) (l : List J) (nd : l.Nodup) (all : ∀ j, j ∈ l) :
    (∏ j, d (b j)) * invariant P (fun j => H (b j)) =
      globalDim P * (Module.finrank ℂ (𝟙_ C ⟶ orderedProduct b l) : ℂ) := by
  rw [← vacuum_sum _ r.isSpherical (hopfLinkCharacter r)
    (hopfLinkCharacter_injective_of_isModular r hm),invariant,Finset.mul_sum]
  have e : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall (fun j => List.mem_toFinset.mpr (all j))
  apply Finset.sum_congr rfl
  intro i _
  rw [modular_classDim r hm,orderedProduct_apply,← List.prod_toFinset _ nd,e,mul_left_comm]
  have s : pivotalDimension ℂ P i.rep = d i := rfl
  rw [s,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← s,modular_reciprocity,mul_div_cancel₀ _ (ribbonSimpleDimension_ne_zero r _)]

variable [Fintype J] (a b : SimpleClass C) (c : J → SimpleClass C)

/-- The dimension formula before taking square roots. -/
theorem modular_joint (l : List J) (nd : l.Nodup) (all : ∀ j, j ∈ l) :
    joint P r.isSpherical 0 (H a) (H b) (fun j => H (c j)) / globalDim P =
      d a * d b * (∏ j, d (c j)) *
        (Module.finrank ℂ (𝟙_ C ⟶ a.rep ⊗ b.rep ⊗ orderedProduct c l) : ℂ) := by
  let t : Option (Option J) → I := fun k => k.elim a (fun j => j.elim b c)
  let w : List (Option (Option J)) := none :: some none :: l.map (some ∘ some)
  have nw : w.Nodup := by
    have m := nd.map (Function.Injective.comp (Option.some_injective (Option J)) (Option.some_injective J))
    simp [w,List.nodup_cons,m]
  have aw : ∀ j, j ∈ w := by
    intro j
    rcases j with _ | (_ | j) <;> simp [w,all]
  have e := modular_invariant r hm t w nw aw
  rw [Fintype.prod_option,Fintype.prod_option] at e
  have eq : orderedProduct t w = a.rep ⊗ b.rep ⊗ orderedProduct c l := by
    simp only [orderedProduct,w,List.foldr_cons,List.foldr_map,t,Option.elim,Function.comp_apply]
  rw [eq] at e
  have et : (fun j => H (t j)) = prepend (H a) (prepend (H b) (fun j => H (c j))) := by
    funext j
    rcases j with _ | (_ | j) <;> rfl
  rw [et] at e
  change d a * (d b * ∏ j, d (c j)) *
    invariant P (prepend (H a) (prepend (H b) (fun j => H (c j)))) = _ at e
  rw [← mul_assoc] at e
  rw [joint_zero,div_eq_iff (globalDim_pos _ r.isSpherical).ne']
  simp only [modular_classDim r hm,Finset.prod_pow,← mul_pow]
  rw [sq, mul_assoc, e]
  ring

theorem modular_strong_row :
    IsIntegral ℤ (strongQuotient P r.isSpherical (H a) (H b) (fun j => H (c j))) := by
  let l := (Finset.univ : Finset J).toList
  have nd : l.Nodup := Finset.nodup_toList _
  have all (j : J) : j ∈ l := Finset.mem_toList.mpr (Finset.mem_univ _)
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [strong_square,modular_joint r hm a b c l nd all,modular_classDim r hm,modular_classDim r hm,
    ← mul_pow,mul_assoc (d a * d b),mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero _
      (mul_ne_zero (ribbonSimpleDimension_ne_zero r a) (ribbonSimpleDimension_ne_zero r b)))]
  exact ((IsIntegral.prod _ (fun j _ => pivotalDimension_isIntegral ℂ P (c j).rep)).mul
    (isIntegral_natCast _)).pow _

theorem modular_strong : IsStronglyIsaacs P r.isSpherical := by
  intro n χ ψ η
  obtain ⟨a,rfl⟩ := modular_rows r hm χ
  obtain ⟨b,rfl⟩ := modular_rows r hm ψ
  choose c hc using fun j => modular_rows r hm (η j)
  rw [← funext hc]
  exact modular_strong_row r hm a b c

end CatLib.SphericalCharacter
