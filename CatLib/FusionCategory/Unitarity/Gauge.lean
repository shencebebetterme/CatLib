/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:53:14 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Tensorators
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso

/-! # Roots and coboundaries of natural automorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]

section
variable [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]

open Limits Semisimple

private theorem simple_root (a : Aut (𝟭 C)) {n : ℕ} (hn : 0 < n) (i : SimpleClass C) :
    ∃ e : i.rep ≅ i.rep, (Aut.of e ^ n).asIso.hom = a.asIso.hom.app i.rep := by
  obtain ⟨z,hz⟩ := endomorphism_simple_eq_smul_id ℂ (show i.rep ⟶ i.rep from a.asIso.hom.app i.rep)
  have nz : z ≠ 0 := by
    intro h
    rw [h,zero_smul] at hz
    apply id_nonzero i.rep
    simpa only [← hz,zero_comp,Functor.id_obj] using (a.asIso.hom_inv_id_app i.rep).symm
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq z hn
  have nb : b ≠ 0 := by
    rintro rfl
    exact nz (hb.symm.trans (zero_pow hn.ne'))
  let e : i.rep ≅ i.rep := ⟨b • 𝟙 _, b⁻¹ • 𝟙 _,
    by simp [smul_smul,nb],by simp [smul_smul,nb]⟩
  have aux (m : ℕ) : (Aut.of e ^ m).asIso.hom = (b ^ m) • 𝟙 i.rep := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Aut.mul_asIso,Iso.trans_hom,ih]
      change ((b ^ m) • 𝟙 i.rep) ≫ (b • 𝟙 i.rep) = _
      rw [Linear.smul_comp,Category.id_comp,smul_smul,pow_succ]
  exact ⟨e,by rw [aux,hb,hz]⟩

/-- Natural automorphisms of the identity admit all positive integral roots. -/
theorem natural_root (ss : ∀ X : C, IsFiniteSemisimple X) (a : Aut (𝟭 C)) {n : ℕ} (hn : 0 < n) :
    ∃ b : Aut (𝟭 C), b ^ n = a := by
  choose e he using simple_root a hn
  let b := isoOfSimpleComponents ℂ (split_of_isAlgClosed C ℂ) ss (𝟭 C) (𝟭 C) e
  have hb (i : SimpleClass C) : b.hom.app i.rep = (e i).hom := isoOfSimpleComponents_hom_app ..
  have eq (i : SimpleClass C) (m : ℕ) :
      (Aut.of b ^ m).asIso.hom.app i.rep = (Aut.of (e i) ^ m).asIso.hom := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ,pow_succ,Aut.mul_asIso,Aut.mul_asIso,Iso.trans_hom,Iso.trans_hom,
        NatTrans.comp_app,ih]
      exact congrArg (fun f => f ≫ _) (hb i)
  refine ⟨Aut.of b, Aut.isoEquiv.injective (Iso.ext (NatTrans.ext (funext fun X => ?_)))⟩
  change (Aut.of b ^ n).asIso.hom.app X = a.asIso.hom.app X
  apply map_ext_simple (𝟭 C) (ss X)
  intro i f
  have p := (Aut.of b ^ n).asIso.hom.naturality f
  rw [eq,he] at p
  exact p.trans (a.asIso.hom.naturality f).symm

end

variable [UnitaryFusionCategory C] [UnitaryFusionCategory D]

/-- The multiplicative coboundary on a pair of objects, mapped along a functor. -/
def boundary (F : C ⥤ D) (X Y : C) : Aut (𝟭 C) →* End (F.obj (X ⊗ Y)) where
  toFun a := End.of (F.map ((a.asIso.hom.app X ⊗ₘ a.asIso.hom.app Y) ≫ a.asIso.inv.app (X ⊗ Y)))
  map_one' := by
    apply End.ext
    change F.map ((𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 _) = 𝟙 _
    simp
  map_mul' a b := by
    apply End.ext
    simp only [Aut.mul_asIso,Iso.trans_hom,Iso.trans_inv,NatTrans.comp_app,
      End.mul_asHom,← F.map_comp,← tensorHom_comp_tensorHom,Category.assoc]
    have h := b.asIso.inv.naturality (a.asIso.hom.app X ⊗ₘ a.asIso.hom.app Y)
    simp only [Functor.id_map] at h
    have e := b.asIso.inv.naturality (a.asIso.inv.app (X ⊗ Y))
    simp only [Functor.id_map,Functor.id_obj] at e
    rw [← reassoc_of% h,e]

end CatLib.Unitary
