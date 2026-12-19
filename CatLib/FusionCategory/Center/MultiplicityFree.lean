/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:52:31 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferRepresentation

/-! # Commutativity detected by the induced unit -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter GrothendieckRing Finset
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C)
local notation "U" => centralInductionObj ℂ (𝟙_ C)

/-- The transfer action on the endomorphisms of the induced unit is faithful. -/
theorem faithful_transfer : Function.Injective (transferRepresentation p U) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x z
  have e := DFunLike.congr_fun z (𝟙 U)
  let := FusionCategory.ofExisting ℂ C
  let B := simpleBasis (C := C) ℂ
  rw [← B.sum_repr x] at e ⊢
  simp only [B,simpleBasis_apply,map_sum,map_zsmul,LinearMap.sum_apply,
    LinearMap.smul_apply,transferRepresentation_of,Category.id_comp,LinearMap.zero_apply,
    ← Int.cast_smul_eq_zsmul ℂ,← transferBasis_apply] at e
  have eq := Fintype.linearIndependent_iff.mp (transferBasis p).linearIndependent _ e
  exact sum_eq_zero fun i _ => by rw [show B.repr x i = 0 from Int.cast_eq_zero.mp (eq i),zero_smul]

include p in
theorem commutative_iff_end :
    IsMulCommutative (GrothendieckRing C) ↔ ∀ f g : U ⟶ U, f ≫ g = g ≫ f := by
  constructor
  · intro h f g
    let B := transferBasis p
    have gen (i j : SimpleClass C) : B i ≫ B j = B j ≫ B i := by
      have e := congrArg (fun x => transferRepresentation p U x (𝟙 U))
        (mul_comm' (of j.rep) (of i.rep))
      simpa only [B,transferBasis_apply,map_mul,Module.End.mul_apply,transferRepresentation_of,
        Category.id_comp] using e
    have t (i : SimpleClass C) : B i ≫ g = g ≫ B i := by
      rw [← B.sum_repr g]
      simp only [Preadditive.comp_sum,Preadditive.sum_comp,Linear.comp_smul,Linear.smul_comp,gen i]
    rw [← B.sum_repr f]
    simp only [Preadditive.comp_sum,Preadditive.sum_comp,Linear.comp_smul,Linear.smul_comp,t]
  · intro h
    refine ⟨⟨fun a b => ?_⟩⟩
    apply faithful_transfer p
    rw [map_mul,map_mul]
    apply LinearMap.ext
    intro s
    let := FusionCategory.ofExisting ℂ C
    have post (x : GrothendieckRing C) (t : U ⟶ U) :
        transferRepresentation p U x t = t ≫ transferRepresentation p U x (𝟙 U) := by
      rw [← (simpleBasis (C := C) ℂ).sum_repr x]
      simp only [simpleBasis_apply,map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply,
        transferRepresentation_of,Category.id_comp,Preadditive.comp_sum,Preadditive.comp_zsmul]
    rw [Module.End.mul_apply,Module.End.mul_apply,post a _,post b (transferRepresentation p U a s),post b s,post a s,
      Category.assoc,Category.assoc,h (transferRepresentation p U b (𝟙 U))]

include p in
theorem commutative_iff_multiplicity_free [IsFusionCategory ℂ (Center C)] :
    IsMulCommutative (GrothendieckRing C) ↔
      ∀ b : SimpleClass (Center C), Module.finrank ℂ (b.rep ⟶ U) ≤ 1 := by
  rw [commutative_iff_end p]
  refine ⟨fun e b => multiplicity_le_one_of_commuting_endomorphisms U b.rep e, ?_⟩
  intro bound f g
  apply Semisimple.map_ext_simple (𝟭 (Center C)) (IsMultifusionCategory.semisimple (k := ℂ) _)
  intro i s
  change s ≫ f ≫ g = s ≫ g ≫ f
  by_cases ns : s = 0
  · simp [ns]
  have one := (bound i).antisymm (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨s,ns⟩)
  have line := (finrank_eq_one_iff_of_nonzero' s ns).mp one
  obtain ⟨a,ea⟩ := line (s ≫ f)
  obtain ⟨b,eb⟩ := line (s ≫ g)
  rw [← Category.assoc,← Category.assoc s g,← ea,← eb,Linear.smul_comp,Linear.smul_comp,
    ← ea,← eb,smul_comm]
end CatLib.InducedUnit
