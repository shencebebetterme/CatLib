/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:54:34 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Gauge
public import CatLib.FusionCategory.Finiteness.Tensorators

/-! # Torsion modulo a change of basis -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]
  [UnitaryFusionCategory C] [UnitaryFusionCategory D]

open DavydovYetter
variable (F : C ⥤ D) [F.Monoidal]

/-- The positive endomorphism measuring failure of coisometry. -/
def defect (X Y : C) : End (F.obj (X ⊗ Y)) := End.of (dagger (μ F X Y) ≫ μ F X Y)

variable {F} [F.Full] [F.Faithful] (h : PreservesDagger F)

private def iter (h : PreservesDagger F) : ℕ → F.CoreMonoidal
  | 0 => Functor.CoreMonoidal.ofLaxMonoidal F
  | n+1 => advance h (iter h n) (Functor.CoreMonoidal.ofLaxMonoidal F)

private theorem iter_add (i d : ℕ) (X Y : C) :
    ((iter h (i+d)).μIso X Y).hom =
    ((iter h i).μIso X Y).hom ≫ (defect F X Y ^ d).asHom := by
  induction d with
  | zero => exact (Category.comp_id _).symm
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ',End.mul_asHom,← Category.assoc,← ih]
    rfl

private def coords (h : PreservesDagger F) (n : ℕ) : TensoratorSpace F :=
  ⟨_, (iter h n).toMonoidal, rfl⟩


omit [UnitaryFusionCategory C] [UnitaryFusionCategory D] [F.Monoidal] in
private theorem lift (e : F ≅ F) :
    ∃ a : 𝟭 C ≅ 𝟭 C, ∀ X, F.map (a.hom.app X) = e.hom.app X := by
  refine ⟨NatIso.ofComponents (fun X => F.preimageIso (e.app X)) ?_,?_⟩
  · intro X Y f
    apply F.map_injective
    simp only [Functor.id_map,Functor.preimageIso_hom,
      Functor.map_comp,Functor.map_preimage,Iso.app_hom]
    exact e.hom.naturality f
  · intro X
    exact F.map_preimage _

variable [F.Additive] [F.Linear ℂ]
include h

/-- Two iterates lie in one orbit by finiteness of tensorator classes.
Cancelling their common initial segment makes a positive power of the
defect into a single coboundary, simultaneously for all pairs. -/
theorem defect_power :
    ∃ (d : ℕ) (_ : 0 < d) (a : Aut (𝟭 C)), ∀ X Y, defect F X Y ^ d = boundary F X Y a := by
  let := finite_tensorator_classes ℂ F
  let q (n : ℕ) := Quotient.mk (TensoratorSpace.gaugeSetoid F) (coords h n)
  obtain ⟨i,j,lt,e⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := q) (fun _ => Set.mem_univ _)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  obtain ⟨g,hg⟩ := Quotient.exact e
  obtain ⟨a,ha⟩ := lift g
  refine ⟨d,by omega, Aut.of a.symm, fun X Y => End.ext ?_⟩
  have eq := hg X Y
  change ((iter h i).μIso X Y).hom ≫ g.hom.app (X ⊗ Y) =
    (g.hom.app X ⊗ₘ g.hom.app Y) ≫ ((iter h (i+d)).μIso X Y).hom at eq
  have nat : (F.map (a.hom.app X) ⊗ₘ F.map (a.hom.app Y)) ≫ ((iter h i).μIso X Y).hom =
      ((iter h i).μIso X Y).hom ≫ F.map (a.hom.app X ⊗ₘ a.hom.app Y) := by
    let := (iter h i).toMonoidal
    exact μ_natural F (a.hom.app X) (a.hom.app Y)
  rw [iter_add, ← ha, ← ha, ← ha, ← Category.assoc, nat, Category.assoc, cancel_epi] at eq
  change _ = F.map ((a.inv.app X ⊗ₘ a.inv.app Y) ≫ a.hom.app (X ⊗ Y))
  rw [F.map_comp, eq, ← Category.assoc, ← F.map_comp,tensorHom_comp_tensorHom,
    a.inv_hom_id_app,a.inv_hom_id_app,id_tensorHom_id,F.map_id,Category.id_comp]

end CatLib.Unitary
