/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:11:10 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.SubgroupAlgebraCoefficients
public import CatLib.Models.GradedVec.TwistedFusion
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects

/-! # The subgroup algebra as a sum of homogeneous lines

The product of two summand lines factors through the line of their
product by an isomorphism. No normalization of the cocycle is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory Limits
open scoped Classical MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] (H : Subgroup G)
  {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
  (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "A" => algebra H (Set.toFinite _) ψ hψ hω
abbrev algebraLine (x : G) : TwistedGradedVec ω hω := GradedVec.line k x
local notation "L" => algebraLine hω
local notation "j" => basisInclusion (k := k) H (Set.toFinite _)
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
attribute [local instance] Abelian.hasFiniteBiproducts

omit [Group G] [Finite G] in
theorem line_hom_zero {a b : G} (ne : a ≠ b) (f : line k a ⟶ line k b) : f = 0 := by
  apply (fromLineEquiv _ a).injective
  exact (line_off k ne.symm).elim _ _

theorem basis_presentation [Fintype H] :
    ∃ p : ∀ a : H, (A).X ⟶ L a.val,
      (∀ a, j a ≫ p a = 𝟙 _) ∧ (∀ a b, a ≠ b → j a ≫ p b = 0) ∧
      ∑ a, p a ≫ j a = 𝟙 (A).X := by
  have split (a : H) : ∃ p : (A).X ⟶ L a.val, j a ≫ p = 𝟙 _ := by
    exact (IsMultifusionCategory.semisimple (k := k) (C := GradedVec k G)
      (supportedLines k H (Set.toFinite _))).simple_map_retract (basisInclusion_ne_zero H _ a)
  choose p hp using split
  have off (a b : H) (ne : a ≠ b) : j a ≫ p b = 0 :=
    line_hom_zero (fun h => ne (Subtype.ext h)) _
  refine ⟨p,hp,off,?_⟩
  let t := ∑ a, p a ≫ j a
  have eq (a : H) : j a ≫ t = j a := by
    unfold t
    rw [Preadditive.comp_sum, Finset.sum_eq_single a]
    · rw [← Category.assoc,hp,Category.id_comp]
    · intro b _ ne
      rw [← Category.assoc,off _ _ ne.symm,zero_comp]
    · simp
  change t = 𝟙 _
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨x⟩
  apply ModuleCat.hom_ext
  ext v
  change t.hom.app ⟨x⟩ v = v
  by_cases h : x ∈ H
  · let a : H := ⟨x,h⟩
    have d := congrArg (fun f => (fromLineEquiv (supportedLines k H (Set.toFinite _)) a.val) f) (eq a)
    change t.hom.app ⟨x⟩ ((j a).hom.app ⟨x⟩ (lineVector x)) = (j a).hom.app ⟨x⟩ (lineVector x) at d
    unfold basisInclusion at d
    erw [fromLine_vector] at d
    rw [eq_smul_basisVector H (Set.toFinite _) a v, map_smul, d]
  · rw [off_zero H (Set.toFinite _) h v,map_zero]

theorem basis_mul (a b : H) :
    ∃ e : L a.val ⊗ L b.val ≅ L (a*b).val,
      ((show L a.val ⟶ (A).X from j a) ⊗ₘ (show L b.val ⟶ (A).X from j b)) ≫ μ[(A).X] =
        e.hom ≫ j (a*b) := by
  let m : L a.val ⊗ L b.val ⟶ (A).X := ((show L a.val ⟶ (A).X from j a) ⊗ₘ (show L b.val ⟶ (A).X from j b)) ≫ μ[(A).X]
  have nz : m ≠ 0 := by
    intro h
    let v := pureTensor (line k a.val).obj (line k b.val).obj rfl (lineVector a.val) (lineVector b.val)
    have eq := congrArg (fun f : L a.val ⊗ L b.val ⟶ (A).X =>
      f.hom.app ⟨a.val*b.val⟩ v ⟨(a*b).property⟩) h
    change (multiplication H (Set.toFinite _) ψ).app _ (((j a).hom ⊗ₘ (j b).hom).app _ v) _ = 0 at eq
    simp only [v, tensorHom_pureTensor, basisInclusion, fromLine_vector] at eq
    erw [multiplication_apply H (Set.toFinite _) ψ a.property b.property] at eq
    simp [basisVector] at eq
  let := Fintype.ofFinite H
  obtain ⟨p,_,_,total⟩ := basis_presentation H hω ψ hψ
  let t : L a.val ⊗ L b.val ≅ L (a*b).val := lineTensorIso k a.val b.val
  have fac : m = (m ≫ p (a*b)) ≫ j (a*b) := by
    calc
      m = m ≫ 𝟙 (A).X := (Category.comp_id _).symm
      _ = _ := by
        rw [← total,Preadditive.comp_sum,Finset.sum_eq_single (a*b)]
        · exact (Category.assoc ..).symm
        · intro c _ ne
          have z : t.inv ≫ m ≫ p c = 0 := line_hom_zero (fun h => ne (Subtype.ext h.symm)) _
          have h : m ≫ p c = 0 := (cancel_epi t.inv).mp (by rw [z,comp_zero])
          rw [← Category.assoc,h,zero_comp]
        · simp
  let : Simple (L (a*b).val) := simple_line k _
  let : Simple (L a.val ⊗ L b.val) := Simple.of_iso t
  have n : m ≫ p (a*b) ≠ 0 := fun h => nz (fac.trans (by rw [h,zero_comp]))
  let := isIso_of_hom_simple n
  exact ⟨asIso (m ≫ p (a*b)),fac⟩

end CatLib.GradedVec.SubgroupAlgebra
