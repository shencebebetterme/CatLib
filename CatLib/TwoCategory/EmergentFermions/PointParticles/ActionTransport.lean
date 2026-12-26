/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.EmergentFermions.PointParticles.Equivariantization

@[expose] public section
/-! # Objects with an action in equivalent categories -/

universe w v v' v'' u u' u''

open CategoryTheory Functor.LaxMonoidal

namespace CatLib.HigherCategory.EmergentFermions.Equivariantization

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {C : Type u'} [Category.{v'} C]
  [MonoidalCategory C] {W : E ⥤ C} [W.Monoidal] {G : Type w} [Group G] {g₀ : G}
  {p : ∀ V : C, V ⟶ V} (t : Equivariantization W G g₀ p)
include t

/-- The source may be replaced by a category with a full and essentially surjective functor to
it. -/
def precomp {E' : Type u''} [Category.{v''} E'] [MonoidalCategory E'] (Q : E' ⥤ E) [Q.Monoidal]
    [Q.Full] [Q.EssSurj] : Equivariantization (Q ⋙ W) G g₀ p where
  act g X := t.act g (Q.obj X)
  act_one X := t.act_one _
  act_mul g h X := t.act_mul g h _
  act_parity X := t.act_parity _
  naturality g _ _ f := t.naturality g (Q.map f)
  unit g := by
    rw [Functor.LaxMonoidal.comp_ε, Category.assoc, t.naturality, ← Category.assoc, t.unit]
  tensor g X Y := by
    rw [Functor.LaxMonoidal.comp_μ, Category.assoc, t.naturality, ← Category.assoc, t.tensor,
      Category.assoc]
  exists_map φ hφ := by
    obtain ⟨f, hf⟩ := t.exists_map φ hφ
    exact ⟨Q.preimage f, by rw [Functor.comp_map, Q.map_preimage, hf]⟩
  exists_obj V ρ h₁ h₂ h₀ := by
    obtain ⟨X, i, hi⟩ := t.exists_obj V ρ h₁ h₂ h₀
    let j := Q.objObjPreimageIso X
    refine ⟨Q.objPreimage X, W.mapIso j ≪≫ i, fun g => ?_⟩
    have := t.naturality g j.hom
    rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← this, Category.assoc, hi,
      Category.assoc]

end CatLib.HigherCategory.EmergentFermions.Equivariantization
