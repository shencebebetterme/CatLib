/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:16:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutSubquotient
public import CatLib.FusionCategory.Frobenius.SubmoduleDefect

/-! # The addition quotient at a tensor cut

For a left kernel and a right image the reference norm has exact
addition quotient. Project onto the kernel on the left and take the
complement. The projection preserves the right image by interchange.
Only the left side needs to have contractive projections.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {U V X T Y Z : C} {κ : Type*} [Fintype κ]
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (d : Basis κ k (Y ⟶ Z)) (A B : Submodule k (Y ⟶ Z))

private theorem sum_parts (p : (Y ⟶ Z) → (Y ⟶ Z))
    (ha : ∀ z, p z ∈ A) (hb : ∀ z ∈ A ⊔ B, z - p z ∈ B)
    (hle : ∀ z, coordSupNorm v d (p z) ≤ coordSupNorm v d z)
    (h : IsNonarchimedean v) : SplitsSum v d A B := by
  intro z
  refine ⟨(⟨p z.val, ha _⟩, ⟨z.val - p z.val, hb _ z.property⟩), ?_, ?_⟩
  · exact Subtype.ext (add_sub_cancel _ _)
  · exact max_le (hle _) ((coordSupNorm_sub v h d _ _).trans (max_le le_rfl (hle _)))

omit [Fintype κ] in
private theorem kernel_fixed (q : U ⟶ X) [IsSplitEpi q] (r : U ⟶ kernel q)
    (hr : kernel.ι q ≫ r = 𝟙 _) (z : Y ⟶ U ⊗ V) (hz : z ≫ q ▷ V = 0) :
    z ≫ (r ≫ kernel.ι q) ▷ V = z := by
  let b := section_ q
  have hb : b ≫ q = 𝟙 _ := IsSplitEpi.id q
  let f := 𝟙 U - q ≫ b
  have h : f ≫ q = 0 := by
    unfold f
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,
      hb, Category.comp_id, sub_self]
  have hp : f ≫ r ≫ kernel.ι q = f := by
    conv_lhs => rw [← kernel.lift_ι q f h, Category.assoc, ← Category.assoc (kernel.ι q),
      hr, Category.id_comp, kernel.lift_ι]
  have he : z ≫ f ▷ V = z := by
    change z ≫ (tensorRight V).map (𝟙 U - q ≫ b) = z
    rw [Functor.map_sub, (tensorRight V).map_id, (tensorRight V).map_comp]
    change z ≫ (𝟙 (U ⊗ V) - (q ▷ V) ≫ b ▷ V) = z
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hz,
      zero_comp, sub_zero]
  calc
    _ = (z ≫ f ▷ V) ≫ (r ≫ kernel.ι q) ▷ V := by rw [he]
    _ = z := by rw [Category.assoc, ← comp_whiskerRight, hp, he]

include hv in
theorem LeftSplit.splitsSum (e : Z ≅ U ⊗ V)
    (hn : LeftSplit U V (fun z : Y ⟶ U ⊗ V => coordSupNorm v d (z ≫ e.inv)))
    (q : U ⟶ X) [IsSplitEpi q] (i : T ⟶ V)
    (ha : ∀ z, z ∈ A ↔ (z ≫ e.hom) ≫ q ▷ V = 0)
    (hb : ∀ z, z ∈ B ↔ ∃ y, y ≫ U ◁ i = z ≫ e.hom) :
    SplitsSum v d A B := by
  obtain ⟨r, hr, hle⟩ := hn (kernel.ι q)
  let p := r ≫ kernel.ι q
  let f := e.hom ≫ p ▷ V ≫ e.inv
  apply sum_parts v d A B (fun z => z ≫ f) _ _ _ hv
  · intro z
    rw [ha]
    simp [f, p, ← comp_whiskerRight]
  · intro z hz
    obtain ⟨a, hA, b, hB, rfl⟩ := Submodule.mem_sup.mp hz
    have he : a ≫ f = a := by
      unfold f p
      rw [← Category.assoc, ← Category.assoc,
        kernel_fixed q r hr _ ((ha a).mp hA), Category.assoc, e.hom_inv_id, Category.comp_id]
    rw [Preadditive.add_comp, he, add_sub_add_left_eq_sub]
    apply B.sub_mem hB
    obtain ⟨y, hy⟩ := (hb b).mp hB
    apply (hb _).mpr
    refine ⟨y ≫ p ▷ T, ?_⟩
    simp only [f, Category.assoc, e.inv_hom_id, Category.comp_id,
      whisker_exchange, ← Category.assoc b, ← hy]
  · intro z
    simpa only [f, Category.assoc, e.hom_inv_id, Category.comp_id] using hle (z ≫ e.hom)

end CatLib.Frobenius
