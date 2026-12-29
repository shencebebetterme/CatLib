/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:37:50 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.RelabelAction

/-! # Fixed homogeneous lines with characters -/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory CategoricalGroupAction FusionChannels
set_option backward.isDefEq.respectTransparency false

variable {I k : Type z} {M : Type} [DecidableEq I] [DecidableEq M] [Field k]
  {N : Rules I M}

namespace Relabel
local notation "R" => fun t : N.Relabel N => CategoryTheory.Equivalence.functor
  (GradedVec.reindex (k := k) (Relabel.equiv t))

theorem lineIso_inv_trans {e f t : N.Relabel N} {a : I} (he : e.equiv a = a)
    (hf : f.equiv a = a) (ht : t.equiv a = a) (h : t = e.trans f)
    (w : ((R) f ⋙ (R) e).obj (GradedVec.line k a) = ((R) t).obj (GradedVec.line k a)) :
    ((R) e).map (f.lineIso _ _ hf).inv ≫ (e.lineIso _ _ he).inv =
      eqToHom w ≫ (t.lineIso _ _ ht).inv := by
  subst t
  refine Eq.trans ?_ (Category.id_comp _).symm
  apply hom_ext
  intro i
  rfl

end Relabel

namespace Symmetry

variable {G : Type*} [Group G] [Fintype I] [Fintype M] {A : N.Recoupling k}
  (s : Symmetry A G) {a : I} (h : ∀ g, (s.relabel g).equiv a = a) (χ : G →* k)

def linearization (g : G) : (s.step g).obj (GradedVec.line k a) ≅ (GradedVec.line k a : A.Space) where
  hom := χ g • ((s.relabel g).lineIso _ _ (h g)).inv
  inv := χ g⁻¹ • ((s.relabel g).lineIso _ _ (h g)).hom
  hom_inv_id := by
    rw [Linear.smul_comp,Linear.comp_smul,Iso.inv_hom_id,smul_smul,← map_mul]
    simp
  inv_hom_id := by
    rw [Linear.smul_comp,Linear.comp_smul,Iso.hom_inv_id,smul_smul,← map_mul]
    simp

/-- Choosing a character on a fixed line gives an equivariant lift. -/
def fixedLine : letI := s.action; EquivariantObject G A.Space := by
  letI := s.action
  letI := s.tensorAction
  exact {
    obj := GradedVec.line k a
    u := s.linearization h χ
    mul g l := by
      rw [show (mulIso A.Space g l).hom = _ from ofStrict_mulIso s.step s.step_one s.step_mul g l,
        eqToHom_app]
      simp only [linearization,Functor.map_smul,Linear.smul_comp,Linear.comp_smul,smul_smul,
        map_mul]
      exact congrArg (fun f => (χ g * χ l) • f)
        (Relabel.lineIso_inv_trans (h g) (h l) (h _) (s.mul g l) _) }

end Symmetry
end CatLib.FusionMultiplicity.Rules
