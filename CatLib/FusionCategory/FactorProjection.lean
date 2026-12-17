/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:47:01 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Gap

/-! # Recognizing common factors of an internal algebra product -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonObj MonoidalPreadditive
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  {V H D U : Mon C}

/-- Multiplication by the unit of the factor is the corresponding idempotent. -/
structure AlgebraBlock (f : V ⟶ H) where
  ι : H.X ⟶ V.X
  section_π : ι ≫ f.hom = 𝟙 _
  projection : (η[H.X] ≫ ι) ▷ V.X ≫ μ[V.X] = (λ_ V.X).hom ≫ f.hom ≫ ι

namespace AlgebraBlock
variable {f : V ⟶ H} {g : V ⟶ D} (s : AlgebraBlock f) (t : AlgebraBlock g)

def transport (a : U ≅ V) : AlgebraBlock (a.hom ≫ f) where
  ι := s.ι ≫ a.inv.hom
  section_π := by
    have h : a.inv.hom ≫ a.hom.hom = 𝟙 _ := congrArg Mon.Hom.hom a.inv_hom_id
    change _ ≫ a.hom.hom ≫ f.hom = _
    rw [Category.assoc,← Category.assoc a.inv.hom,h,Category.id_comp,s.section_π]
  projection := by
    have h : a.inv.hom ≫ a.hom.hom = 𝟙 _ := congrArg Mon.Hom.hom a.inv_hom_id
    let : IsIso a.hom.hom := inferInstanceAs (IsIso ((Mon.forget C).map a.hom))
    apply (cancel_mono a.hom.hom).mp
    change _ = (_ ≫ (a.hom.hom ≫ f.hom) ≫ s.ι ≫ a.inv.hom) ≫ _
    rw [Category.assoc,IsMonHom.mul_hom,← Category.assoc,whiskerRight_comp_tensorHom]
    simp only [Category.assoc,h,Category.comp_id]
    rw [MonoidalCategory.tensorHom_def',Category.assoc,s.projection,
      leftUnitor_naturality_assoc]

variable (k) in
theorem factors (s : AlgebraBlock f) (h : Module.finrank k (𝟙_ C ⟶ D.X) = 1)
    (nz : s.ι ≫ g.hom ≠ 0) : f.hom ≫ s.ι ≫ g.hom = g.hom := by
  let u := η[H.X] ≫ s.ι
  have e : (𝟙_ C) ◁ g.hom ≫ (u ≫ g.hom) ▷ D.X ≫ μ[D.X] =
      (λ_ V.X).hom ≫ f.hom ≫ s.ι ≫ g.hom := by
    rw [← MonoidalCategory.tensorHom_def'_assoc,← whiskerRight_comp_tensorHom_assoc,
      ← IsMonHom.mul_hom,← Category.assoc,s.projection]
    simp only [Category.assoc]
  have ne : u ≫ g.hom ≠ 0 := by
    intro z
    rw [z,zero_whiskerRight,zero_comp,comp_zero,eq_comm] at e
    have j := (cancel_epi (λ_ V.X).hom).mp (e.trans (comp_zero).symm)
    exact nz (by rw [← Category.id_comp (s.ι ≫ g.hom),← s.section_π,Category.assoc,j,comp_zero])
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' _ ne).mp h η[D.X]
  have eq : g.hom = a • (f.hom ≫ s.ι ≫ g.hom) := by
    apply (cancel_epi (λ_ V.X).hom).mp
    rw [Linear.comp_smul,← e,← Linear.comp_smul,← Linear.smul_comp,
      ← MonoidalLinear.smul_whiskerRight,ha,MonObj.one_mul,leftUnitor_naturality]
  calc
    _ = f.hom ≫ s.ι ≫ (a • (f.hom ≫ s.ι ≫ g.hom)) := by rw [← eq]
    _ = g.hom := by
      rw [Linear.comp_smul,Linear.comp_smul,← Category.assoc s.ι,s.section_π,Category.id_comp,← eq]

variable (k) in
/-- Two connected factors are isomorphic whenever their projections overlap. -/
theorem iso_of_overlap (s : AlgebraBlock f) (t : AlgebraBlock g)
    (h : Module.finrank k (𝟙_ C ⟶ H.X) = 1) (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1)
    (nz : s.ι ≫ g.hom ≠ 0) : Nonempty (H ≅ D) := by
  have a := factors k s d nz
  have m : t.ι ≫ f.hom ≠ 0 := by
    intro z
    apply nz
    have q : 𝟙 D.X = 0 := by
      rw [← t.section_π,← a,← Category.assoc,z,zero_comp]
    rw [← Category.comp_id (s.ι ≫ g.hom),q,comp_zero]
  have b := factors k t h m
  let e : H.X ≅ D.X := {
    hom := s.ι ≫ g.hom
    inv := t.ι ≫ f.hom
    hom_inv_id := by rw [Category.assoc,b,s.section_π]
    inv_hom_id := by rw [Category.assoc,a,t.section_π] }
  have eq : f.hom ≫ e.hom = g.hom := a
  let : IsSplitEpi f.hom := IsSplitEpi.mk' ⟨s.ι,s.section_π⟩
  let : IsSplitEpi (f.hom ⊗ₘ f.hom) :=
    IsSplitEpi.mk' ⟨s.ι ⊗ₘ s.ι,by rw [tensorHom_comp_tensorHom,s.section_π]; simp⟩
  let : IsMonHom e.hom := {
    one_hom := by rw [← IsMonHom.one_hom f.hom,Category.assoc,eq,IsMonHom.one_hom]
    mul_hom := by
      apply (cancel_epi (f.hom ⊗ₘ f.hom)).mp
      rw [← Category.assoc,← IsMonHom.mul_hom,Category.assoc,eq,
        tensorHom_comp_tensorHom_assoc,eq,IsMonHom.mul_hom] }
  exact ⟨Mon.mkIso' e⟩

end AlgebraBlock
end CatLib
