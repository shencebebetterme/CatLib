/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:47:01 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.TensorCategory.FreeModule.CentralFull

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

include s in
/-- An arrow out of a factor is an algebra map whenever its composite
with the projection is an algebra map. -/
theorem isMonHom_of_comp {y : H.X ⟶ D.X} (eq : f.hom ≫ y = g.hom) : IsMonHom y := by
  let : IsSplitEpi f.hom := IsSplitEpi.mk' ⟨s.ι,s.section_π⟩
  let : IsSplitEpi (f.hom ⊗ₘ f.hom) :=
    IsSplitEpi.mk' ⟨s.ι ⊗ₘ s.ι,by rw [tensorHom_comp_tensorHom,s.section_π]; simp⟩
  exact {
    one_hom := by rw [← IsMonHom.one_hom f.hom,Category.assoc,eq,IsMonHom.one_hom]
    mul_hom := by
      apply (cancel_epi (f.hom ⊗ₘ f.hom)).mp
      rw [← Category.assoc,← IsMonHom.mul_hom,Category.assoc,eq,
        tensorHom_comp_tensorHom_assoc,eq,IsMonHom.mul_hom] }

variable (k) in
/-- A map to a connected algebra that is nonzero on a factor descends
to an algebra map from that factor. -/
def descend (s : AlgebraBlock f)
    (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1)
    (nz : s.ι ≫ g.hom ≠ 0) : H ⟶ D := by
  have := s.isMonHom_of_comp (factors k s d nz)
  exact Mon.ofHom (s.ι ≫ g.hom)

variable (k) in
theorem overlap_symm (s : AlgebraBlock f) (t : AlgebraBlock g)
    (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1)
    (nz : s.ι ≫ g.hom ≠ 0) : t.ι ≫ f.hom ≠ 0 := by
  have a := factors k s d nz
  intro z
  apply nz
  have q : 𝟙 D.X = 0 := by
    rw [← t.section_π,← a,← Category.assoc,z,zero_comp]
  rw [← Category.comp_id (s.ι ≫ g.hom),q,comp_zero]

variable (k) in
/-- Two connected factors are isomorphic whenever their projections overlap. -/
def overlapIso (s : AlgebraBlock f) (t : AlgebraBlock g)
    (h : Module.finrank k (𝟙_ C ⟶ H.X) = 1) (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1)
    (nz : s.ι ≫ g.hom ≠ 0) : H ≅ D := by
  have a := factors k s d nz
  have m := overlap_symm k s t d nz
  have b := factors k t h m
  let e : H.X ≅ D.X := {
    hom := s.ι ≫ g.hom
    inv := t.ι ≫ f.hom
    hom_inv_id := by rw [Category.assoc,b,s.section_π]
    inv_hom_id := by rw [Category.assoc,a,t.section_π] }
  have eq : f.hom ≫ e.hom = g.hom := a
  have := s.isMonHom_of_comp eq
  exact Mon.mkIso' e

variable (k) in
theorem iso_of_overlap (s : AlgebraBlock f) (t : AlgebraBlock g)
    (h : Module.finrank k (𝟙_ C ⟶ H.X) = 1) (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1)
    (nz : s.ι ≫ g.hom ≠ 0) : Nonempty (H ≅ D) :=
  ⟨overlapIso k s t h d nz⟩

variable (k) in
theorem ne_zero_of_connected (g : V ⟶ D) (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1) :
    g.hom ≠ 0 :=
  fun h => TensorCategory.one_ne_zero_of_finrank_eq_one k d
    (by rw [← IsMonHom.one_hom g.hom, h, comp_zero])

variable (k) in
/-- At least one projection in a finite product decomposition survives
under any algebra homomorphism into a connected algebra. -/
theorem exists_overlap {I : Type*} [Fintype I] {P : I → Mon C} {p : ∀ i, V ⟶ P i}
    (b : ∀ i, AlgebraBlock (p i)) (total : ∑ i, (p i).hom ≫ (b i).ι = 𝟙 V.X)
    (g : V ⟶ D) (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1) :
    ∃ i, (b i).ι ≫ g.hom ≠ 0 := by
  by_contra! q
  have h : g.hom = 0 := by
    rw [← Category.id_comp g.hom, ← total, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, q i, comp_zero]
  exact ne_zero_of_connected k g d h

end AlgebraBlock
end CatLib
