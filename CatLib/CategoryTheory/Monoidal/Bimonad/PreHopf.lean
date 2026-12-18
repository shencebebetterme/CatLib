/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:27:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.HopfEquivalence
public import CatLib.CategoryTheory.Monoidal.Bimonad.Maschke
public import CatLib.CategoryTheory.Monoidal.Bimonad.Fusion

/-! # Descent and Maschke for right pre-Hopf monads -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

open Category Limits

theorem rightPreHopf_iff :
    RightPreHopf T ↔ ∀ X, IsIso (rightFusion T X (𝟙_ C)) := by
  rw [right_iff]
  unfold RightPreHopf projection
  exact forall_congr' fun M => isIso_comp_left_iff _ _

theorem maschke_pre (h : RightPreHopf T) :
    (Semisimple T ↔ Nonempty (MonadSeparation T)) ∧
    (Nonempty (MonadSeparation T) ↔ NormalizedCointegral T) := by
  have a := @cointegral_of_semisimple C _ _ T _
  have b := separable_of_cointegral h
  have c : Nonempty (MonadSeparation T) → Semisimple T := fun ⟨t⟩ => semisimple_of_separable t
  exact ⟨⟨b ∘ a,c⟩,⟨a ∘ c,b⟩⟩

namespace RightModule
variable {M : RightModule T} {X : C}

theorem induce_iff {Y : C} (e : (free T).obj X ≅ M)
    (i : Y ⟶ M.obj.A) (hi : i ≫ M.ρ.f = i ≫ trivial T M.obj.A) (u : Y ⟶ X) :
    (free T).map u = induce i hi ≫ e.inv ↔ u ≫ T.η.app X ≫ e.hom.map.f = i := by
  rw [← cancel_mono e.hom,assoc,e.inv_hom_id,comp_id]
  rw [← (forget T).map_injective.eq_iff,← (freeEquiv Y M.obj).injective.eq_iff]
  change T.η.app Y ≫ T.map u ≫ e.hom.map.f = freeEquiv Y M.obj ((freeEquiv Y M.obj).symm i) ↔ _
  erw [Equiv.apply_symm_apply,← T.unit_naturality_assoc C u]

noncomputable def ofIso [(free T).Full] [(free T).Faithful] (e : (free T).obj X ≅ M) :
    M.Coinvariants where
  X := X
  i := T.η.app X ≫ e.hom.map.f
  eq := generator e.hom
  limit := by
    refine Fork.IsLimit.mk _ (fun s =>
      (free T).preimage (induce s.ι s.condition ≫ e.inv)) ?_ ?_
    · intro s
      exact (induce_iff e _ s.condition _).mp ((free T).map_preimage _)
    · intro s m hm
      apply (free T).map_injective
      rw [Functor.map_preimage]
      exact (induce_iff e _ s.condition _).mpr hm

theorem preserved_of_induce (h : RightPreHopf T) (c : M.Coinvariants)
    [IsIso (induce c.i c.eq)] : c.Preserved := by
  obtain ⟨d,hd,he,-⟩ := M.exists_descent h
  let j := T.map c.i ≫ M.obj.a
  have ji : IsIso j := T.forget.map_isIso ((forget T).map (induce c.i c.eq))
  have := h M.obj
  have pi : IsIso (projection M.obj).f := T.forget.map_isIso (projection M.obj)
  have dd : d.f ≫ (projection M.obj).f = M.ρ.f := congrArg T.forget.map hd
  have dt : T.η.app M.obj.A ≫ (projection M.obj).f = trivial T M.obj.A := unit_projection _
  have lin : T.map d.f ≫ T.μ.app M.obj.A = M.obj.a ≫ d.f := d.h
  have hi : c.i ≫ d.f = c.i ≫ T.η.app M.obj.A := by
    apply (cancel_mono (projection M.obj).f).mp
    rw [assoc,assoc,dd,dt,c.eq]
  have jd : j ≫ d.f = T.map c.i := by
    unfold j
    rw [assoc,← lin,← T.map_comp_assoc,hi,T.map_comp,assoc,T.right_unit]; simp
  refine ⟨Fork.IsLimit.mk _ (fun s => s.ι ≫ M.obj.a ≫ inv j) ?_ ?_⟩
  · intro s
    have eq : s.ι ≫ T.map d.f = s.ι ≫ T.map (T.η.app M.obj.A) := by
      apply (cancel_mono (T.map (projection M.obj).f)).mp
      rw [assoc,assoc,← T.map_comp,← T.map_comp,dd,dt]
      exact s.condition
    change (s.ι ≫ M.obj.a ≫ inv j) ≫ T.map c.i = s.ι
    rw [← jd,assoc,assoc,IsIso.inv_hom_id_assoc,← lin,← assoc,eq,assoc,T.right_unit]; simp
  · intro s m hm
    change m ≫ T.map c.i = s.ι at hm
    apply (cancel_mono j).mp
    rw [assoc,assoc,IsIso.inv_hom_id,comp_id,← hm,assoc]

theorem fundamental_pre (h : RightPreHopf T) :
    (free T).IsEquivalence ↔ T.toFunctor.ReflectsIsomorphisms ∧ HasPreserved T := by
  refine ⟨fun e => ⟨reflects,?_⟩,fun ⟨r,p⟩ => (equivalence_iff h p).mpr r⟩
  intro N
  let u := (free T).objObjPreimageIso N
  let c := ofIso u
  have z : induce c.i c.eq = u.hom := by
    apply Hom.ext
    exact (freeEquiv _ _).symm_apply_apply u.hom.map
  have j : IsIso (induce c.i c.eq) := by rw [z]; infer_instance
  exact ⟨c,preserved_of_induce h c⟩

end RightModule
end CatLib.Bimonad
