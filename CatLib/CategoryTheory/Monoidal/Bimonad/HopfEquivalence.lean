/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:55:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Decomposition

/-! # Comonadicity on the coinvariant pairs for Hopf modules -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]
open Limits
namespace RightModule
variable (M : RightModule T)

variable (h : RightPreHopf T) (p : HasPreserved T)

include h p in
theorem essSurj : (free T).EssSurj where
  mem_essImage N := by
    obtain ⟨c,t⟩ := p N
    let _ := decomposition h c t
    exact ⟨c.X,⟨asIso (induce c.i c.eq)⟩⟩

section
variable [T.toFunctor.ReflectsIsomorphisms]

include h in
theorem unit_iso (Y : C) (c : ((free T).obj Y).Coinvariants) (t : c.Preserved) :
    ∃ u : Y ≅ c.X, u.hom ≫ c.i = T.η.app Y := by
  let N := (free T).obj Y
  have eq : T.η.app Y ≫ N.ρ.f = T.η.app Y ≫ trivial T N.obj.A := by
    have e := generator (𝟙 N)
    change (T.η.app Y ≫ 𝟙 (T.obj Y)) ≫ _ = (T.η.app Y ≫ 𝟙 (T.obj Y)) ≫ _ at e
    simpa only [Category.comp_id] using e
  obtain ⟨u,hu⟩ := Fork.IsLimit.lift' c.limit _ eq
  change u ≫ c.i = T.η.app Y at hu
  let _ := decomposition h c t
  let _ : IsIso (T.map c.i ≫ T.μ.app Y) :=
    T.forget.map_isIso ((forget T).map (induce c.i c.eq))
  have w : T.map u ≫ T.map c.i ≫ T.μ.app Y = 𝟙 _ := by
    rw [← T.map_comp_assoc,hu,T.right_unit]
  let _ : IsIso (T.map u) := isIso_of_comp_hom_eq_id _ w
  let _ := isIso_of_reflects_iso u T.toFunctor
  exact ⟨asIso u,hu⟩

include h p in
theorem faithful : (free T).Faithful where
  map_injective {X Y} f g e := by
    obtain ⟨c,t⟩ := p ((free T).obj Y)
    obtain ⟨u,hu⟩ := unit_iso h Y c t
    let _ : Mono c.i := mono_of_isLimit_fork c.limit
    apply (cancel_mono (u.hom ≫ c.i)).mp
    have l : T.map f = T.map g := congrArg (fun z => T.forget.map ((forget T).map z)) e
    rw [hu,T.unit_naturality C f,T.unit_naturality C g,l]

include h p in
theorem full : (free T).Full where
  map_surjective {X Y} f := by
    obtain ⟨c,t⟩ := p ((free T).obj Y)
    obtain ⟨u,hu⟩ := unit_iso h Y c t
    obtain ⟨g,hg⟩ := Fork.IsLimit.lift' c.limit _ (generator f)
    change g ≫ c.i = T.η.app X ≫ f.map.f at hg
    refine ⟨g ≫ u.inv,Hom.ext ?_⟩
    apply free_ext
    change T.η.app X ≫ T.map (g ≫ u.inv) = T.η.app X ≫ f.map.f
    erw [← T.unit_naturality C (g ≫ u.inv),← hu,Category.assoc,u.inv_hom_id_assoc,hg]

end

theorem reflects [(free T).IsEquivalence] : T.toFunctor.ReflectsIsomorphisms where
  reflects f e := by
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (free T) ?_ inferInstance
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (forget T) ?_ inferInstance
    exact @isIso_of_reflects_iso _ _ _ _ _ _ _ T.forget e inferInstance

include h p in
theorem equivalence_iff : (free T).IsEquivalence ↔ T.toFunctor.ReflectsIsomorphisms :=
  ⟨fun _ => reflects,fun _ => ⟨faithful h p,full h p,essSurj h p⟩⟩

/-- Theorem 4.6. -/
theorem fundamental [LeftRigidCategory C] (s : RightAntipode T) (t : HasPreserved T) :
    (free T).IsEquivalence ↔ T.toFunctor.ReflectsIsomorphisms :=
  equivalence_iff s.rightHopf t

end RightModule
end CatLib.Bimonad
