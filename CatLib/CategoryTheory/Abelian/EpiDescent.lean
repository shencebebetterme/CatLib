/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:02:11 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneBiexact

/-! # Descent of a natural isomorphism along epimorphic presentations -/

@[expose] public section
noncomputable section
namespace CatLib.EpiDescent
open CategoryTheory Category Limits
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [Abelian C] [Abelian D] {U : B ⥤ C} {I : C ⥤ B}
    (p : I ⋙ U ⟶ 𝟭 C) [∀ X, Epi (p.app X)] {F G : C ⥤ D}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]

include p

omit [PreservesFiniteColimits G] in
/-- A family on the image that commutes with every morphism of C
descends through the presentations. -/
theorem extend (t : ∀ Z, F.obj (U.obj Z) ⟶ G.obj (U.obj Z))
    (h : ∀ Z W (f : U.obj Z ⟶ U.obj W), F.map f ≫ t W = t Z ≫ G.map f) :
    ∃ η : F ⟶ G, ∀ Z, η.app (U.obj Z) = t Z := by
  have ex (X : C) : ∃ f : F.obj X ⟶ G.obj X,
      F.map (p.app X) ≫ f = t (I.obj X) ≫ G.map (p.app X) := by
    let q := p.app X
    let r := p.app (kernel q)
    have z : kernel.ι (F.map q) ≫ t (I.obj X) ≫ G.map q = 0 := by
      apply (cancel_epi (F.map r ≫ kernelComparison q F)).mp
      rw [assoc,kernelComparison_comp_ι_assoc,← F.map_comp_assoc,comp_zero]
      erw [← assoc,h (I.obj (kernel q)) (I.obj X) (r ≫ kernel.ι q) =≫ G.map q,assoc,← G.map_comp,
        assoc,kernel.condition,comp_zero,Functor.map_zero,comp_zero]
    exact ⟨Abelian.epiDesc _ _ z,Abelian.comp_epiDesc _ _ z⟩
  choose f w using ex
  have u (X Y : C) (g : X ⟶ Y) :
      U.map (I.map g) ≫ p.app Y = p.app X ≫ g := p.naturality g
  have l {X Y : C} (g : X ⟶ Y) : F.map g ≫ f Y = f X ≫ G.map g := by
    apply (cancel_epi (F.map (p.app X))).mp
    rw [← F.map_comp_assoc,← u,F.map_comp,assoc,w,← assoc,h,assoc,← G.map_comp,u,G.map_comp,
      ← assoc (F.map _),w,assoc]
  refine ⟨⟨f,fun _ _ => l⟩,fun Z => ?_⟩
  apply (cancel_epi (F.map (p.app (U.obj Z)))).mp
  exact (w _).trans (h _ _ _).symm

omit [Abelian C] [Abelian D] [PreservesFiniteLimits F] [PreservesFiniteColimits G] [PreservesFiniteLimits G] in
theorem hom_ext {f g : F ⟶ G} (h : ∀ Z, f.app (U.obj Z) = g.app (U.obj Z)) : f = g := by
  ext X
  apply (cancel_epi (F.map (p.app X))).mp
  exact (f.naturality (p.app X)).trans <| (congrArg (· ≫ G.map (p.app X)) (h _)).trans
    (g.naturality (p.app X)).symm

theorem extendIso (t : ∀ Z, F.obj (U.obj Z) ≅ G.obj (U.obj Z))
    (h : ∀ Z W (f : U.obj Z ⟶ U.obj W), F.map f ≫ (t W).hom = (t Z).hom ≫ G.map f) :
    ∃ e : F ≅ G, ∀ Z, e.hom.app (U.obj Z) = (t Z).hom := by
  obtain ⟨f,l⟩ := extend p (fun Z => (t Z).hom) h
  obtain ⟨g,r⟩ := extend p (fun Z => (t Z).inv) (by
    intro Z W v
    rw [Iso.comp_inv_eq,assoc,h,Iso.inv_hom_id_assoc])
  refine ⟨⟨f,g,hom_ext p (fun Z => ?_),hom_ext p (fun Z => ?_)⟩,l⟩
  · rw [NatTrans.comp_app,l,r,Iso.hom_inv_id,NatTrans.id_app]
  · rw [NatTrans.comp_app,r,l,Iso.inv_hom_id,NatTrans.id_app]

end CatLib.EpiDescent
