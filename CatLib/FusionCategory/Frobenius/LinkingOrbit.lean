/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:20:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinkingIndex
public import CatLib.FusionCategory.Frobenius.LinkingNormProduct

/-! # Full faithfulness on the restricted orbit in Proposition 10.3

At the level of a linking category, the identification of the projected
internal end on the generator suffices. Check Hom dimensions on free
translates by rigidity, then pass to retracts.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory FusionCenter BlockMorita Limits
open scoped Classical MonoidalCategory CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts blockFusion Local.diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V W : A} [Simple U] [Simple V] [Simple W]
    {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)} {w : Retract W (𝟙_ A)}

omit [Simple V] in
private theorem translate_rank (R S : A) (X : Block u v) :
    Module.finrank ℂ (R ⊗ X.obj ⟶ S ⊗ X.obj) =
      Module.finrank ℂ ((Sᘁ : A) ⊗ R ⟶ (homObj X X).obj) :=
  (tensorLeftHomLinearEquiv ℂ _ S (Sᘁ : A) _).symm.finrank_eq.trans
    ((Linear.homCongr ℂ (α_ (Sᘁ : A) R X.obj).symm (Iso.refl X.obj)).finrank_eq.trans
    (tensorRightHomLinearEquiv ℂ _ X.obj (X.objᘁ : A) X.obj).finrank_eq)

private theorem projected_rank [Fintype (SimpleClass (Block u u))] (E : ClosedSimpleClasses ℂ (Block u u))
    (T H : Block u u) (ht : E.property T) :
    Module.finrank ℂ (T.obj ⟶ (E.supportedPart H).obj.obj) =
      Module.finrank ℂ (T.obj ⟶ H.obj) := by
  let p := E.supportedPart H
  let l := Linear.rightComp ℂ T.obj p.ι.hom
  refine (LinearEquiv.ofBijective l ⟨?_,?_⟩).finrank_eq
  · intro f g h
    exact congrArg (fun a => a.hom) ((cancel_mono p.ι).mp
      (show (block u u).homMk f ≫ p.ι = (block u u).homMk g ≫ p.ι from (block u u).hom_ext h))
  · intro f
    exact ⟨(p.lift ht ((block u u).homMk f)).hom,
      congrArg (fun a => a.hom) (p.lift_ι ht ((block u u).homMk f))⟩

omit [Simple W] in
/-- Evaluation on a nonzero simple X detects endomorphisms of F.
Consequently simplicity of the value forces simplicity of the functor. -/
theorem simple_factor (X : Block u v) (F : Block v w) (J : Block u w)
    [Simple X] [Simple J] (e : J.obj ≅ X.obj ⊗ F.obj) : Simple F := by
  let := simple_underlying u w J
  let r := unitSummand X
  let G := tensorLeft X.obj
  let l := G.mapLinearMap ℂ (X := F.obj) (Y := F.obj)
  have inj : Function.Injective l := by
    intro f g h
    change X.obj ◁ f = X.obj ◁ g at h
    have hh : ((X.objᘁ : A) ⊗ X.obj) ◁ f = ((X.objᘁ : A) ⊗ X.obj) ◁ g := by
      apply (cancel_mono (α_ _ _ F.obj).hom).mp
      rw [associator_naturality_right, associator_naturality_right, h]
    have hv : V ◁ f = V ◁ g := by
      let t := r.map (tensorRight F.obj)
      let : Mono t.i := ⟨fun _ _ h' => by
        simpa only [Category.assoc, t.retract, Category.comp_id] using h' =≫ t.r⟩
      apply (cancel_mono t.i).mp
      change V ◁ f ≫ r.i ▷ F.obj = V ◁ g ≫ r.i ▷ F.obj
      rw [whisker_exchange, whisker_exchange, hh]
    let := F.property.1
    apply (cancel_epi (λ_ F.obj).hom).mp
    apply (cancel_epi (v.i ▷ F.obj)).mp
    rw [← leftUnitor_naturality, ← leftUnitor_naturality,
      ← Category.assoc, ← Category.assoc, ← whisker_exchange, ← whisker_exchange, hv]
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have d : Module.finrank ℂ (G.obj F.obj ⟶ G.obj F.obj) = 1 :=
    (Linear.homCongr ℂ e e).finrank_eq.symm.trans (finrank_endomorphism_simple_eq_one ℂ _)
  have nz : 𝟙 F.obj ≠ 0 := by
    intro z
    have h := congrArg G.map z
    rw [G.map_id,G.map_zero] at h
    let : Simple (G.obj F.obj) := Simple.of_iso e.symm
    exact id_nonzero _ h
  have pos : 0 < Module.finrank ℂ (F.obj ⟶ F.obj) := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,nz⟩
  let := (IsMultifusionCategory.semisimple (k := ℂ) F.obj).simple_of_end_finrank_one ℂ
    (le_antisymm (bound.trans_eq d) pos)
  exact simple v w F

variable (F : Block v w) [Simple F]

theorem tensor_injective {Y Z : A} (hy : column v Z) :
    Function.Injective (fun f : Y ⟶ Z => f ▷ F.obj) := by
  let := simple_underlying v w F
  let := oppositeSimple F
  let := simple_underlying w v (opposite F)
  let s := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) F.obj).some
  let b := reversePairing s
  let a := HasRightDual.exact (X := F.obj)
  let r := LocalTrace.splitRight (opposite F).property hy b a
  intro f g h
  have h' := congrArg (fun t => t ▷ (F.objᘁ : A)) h
  have h₁ := (@tensorRightAdjunction A _ _ F.obj (F.objᘁ : A) a).unit.naturality f
  have h₂ := (@tensorRightAdjunction A _ _ F.obj (F.objᘁ : A) a).unit.naturality g
  change f ≫ _ = _ ≫ (f ▷ F.obj) ▷ (F.objᘁ : A) at h₁
  change g ≫ _ = _ ≫ (g ▷ F.obj) ▷ (F.objᘁ : A) at h₂
  rw [h'] at h₁
  exact (cancel_mono r.i).mp (h₁.trans h₂.symm)

variable [Fintype (SimpleClass (Block u u))]
    (E : ClosedSimpleClasses ℂ (Block u u))
    (X : Block u v) (J : Block u w)
    (e : J.obj ≅ X.obj ⊗ F.obj) (a : homObj X X ≅ (E.supportedPart (homObj J J)).obj)

include e a in
omit [Simple V] [Simple W] [Simple F] in
private theorem free_rank {R S : A} (hr : LocalTrace.underlying E R)
    (hs : LocalTrace.underlying E S) :
    Module.finrank ℂ (R ⊗ X.obj ⟶ S ⊗ X.obj) =
    Module.finrank ℂ ((R ⊗ X.obj) ⊗ F.obj ⟶ (S ⊗ X.obj) ⊗ F.obj) := by
  obtain ⟨b,hb⟩ := hs
  let B : Block u u := ⟨S,b⟩
  let t := rightDualIso (HasRightDual.exact (X := B))
    (diagonalPairing (X := B) (Y := opposite B) (HasRightDual.exact (X := B.obj)))
  have hd : LocalTrace.underlying E (Sᘁ : A) :=
    ⟨(opposite B).property, E.isTensor.of_iso t (E.isTensor.dual hb).2⟩
  obtain ⟨c,hc⟩ := ObjectProperty.prop_tensor (Q := LocalTrace.underlying E) hd hr
  let r (Z : A) := whiskerLeftIso Z e ≪≫ (α_ Z X.obj F.obj).symm
  rw [← (Linear.homCongr ℂ (r R) (r S)).finrank_eq, translate_rank R S J, translate_rank R S X]
  exact (Linear.homCongr ℂ (Iso.refl _) ((block u u).ι.mapIso a)).finrank_eq.trans
    (projected_rank E ⟨_,c⟩ _ hc)

local notation "O" => LocalTrace.orbit (LocalTrace.underlying E)

include e a in
/-- Tensoring with F induces bijections on all Hom spaces in the orbit. -/
theorem orbit_bijective {Y Z : A} (hy : O X.obj Y) (hz : O X.obj Z) :
    Function.Bijective (fun f : Y ⟶ Z => f ▷ F.obj) := by
  have he : LocalTrace.underlying E ≤ block u u := fun _ h => h.choose
  refine ⟨tensor_injective F (LocalTrace.orbit_supported he X.property _ hz).2, ?_⟩
  obtain ⟨R,hr,⟨r⟩⟩ := hy
  obtain ⟨S,hs,⟨s⟩⟩ := hz
  let G := tensorRight F.obj
  have sur : Function.Surjective (G.mapLinearMap ℂ (X := R ⊗ X.obj) (Y := S ⊗ X.obj)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (free_rank F E X J e a hr hs)).mp
      (tensor_injective F (tensor_mem_block u v (he _ hs).1 X.property.2).2)
  intro f
  change G.obj Y ⟶ G.obj Z at f
  obtain ⟨g,hg⟩ := sur (G.map r.r ≫ f ≫ G.map s.i)
  refine ⟨r.i ≫ g ≫ s.r, ?_⟩
  change G.map (r.i ≫ g ≫ s.r) = f
  change G.map g = _ at hg
  rw [G.map_comp, G.map_comp, hg]
  simp only [Category.assoc, ← G.map_comp, s.retract, G.map_id, Category.comp_id,
    ← Category.assoc (G.map r.i), r.retract, Category.id_comp]

include e a in
theorem orbit_simple {Y : A} [Simple Y] (hy : O X.obj Y) : Simple (Y ⊗ F.obj) := by
  let G := tensorRight F.obj
  let t := LinearEquiv.ofBijective (G.mapLinearMap ℂ (X := Y) (Y := Y))
    (orbit_bijective F E X J e a hy hy)
  exact (IsMultifusionCategory.semisimple (k := ℂ) _).simple_of_end_finrank_one ℂ
    (t.finrank_eq.symm.trans (finrank_endomorphism_simple_eq_one ℂ Y))

include e a in
theorem orbit_reflects_iso {Y Z : A} [Simple Y] [Simple Z] (hy : O X.obj Y) (hz : O X.obj Z)
    (i : Y ⊗ F.obj ≅ Z ⊗ F.obj) : Nonempty (Y ≅ Z) := by
  let := orbit_simple F E X J e a hy
  obtain ⟨f,h⟩ := (orbit_bijective F E X J e a hy hz).2 i.hom
  have nf : f ≠ 0 := by
    intro z
    apply id_nonzero (Y ⊗ F.obj)
    rw [← i.hom_inv_id, ← h, z]
    simp
  let := isIso_of_hom_simple nf
  exact ⟨asIso f⟩

include e in
omit [Simple V] [Simple W] [Simple F] [Fintype (SimpleClass (Block u u))] in
theorem orbit_map {Y : A} (hy : O X.obj Y) : O J.obj (Y ⊗ F.obj) := by
  obtain ⟨R,hr,⟨r⟩⟩ := hy
  exact ⟨R,hr,⟨(r.map (tensorRight F.obj)).trans
    (Retract.ofIso ((α_ R X.obj F.obj) ≪≫ whiskerLeftIso R e.symm))⟩⟩

include e a in
/-- A simple in EJ occurs in a translate of J. Decompose the same
translate of X and use simplicity of the images of its summands. -/
theorem orbit_lift {K : A} [Simple K] (hk : O J.obj K) :
    ∃ Y : A, Simple Y ∧ O X.obj Y ∧ Nonempty (K ≅ Y ⊗ F.obj) := by
  obtain ⟨R,hr,⟨r⟩⟩ := hk
  let G := tensorRight F.obj
  obtain ⟨m,T,hT,⟨t⟩⟩ := IsMultifusionCategory.semisimple (k := ℂ) (R ⊗ X.obj)
  let b := whiskerLeftIso R e ≪≫ (α_ R X.obj F.obj).symm ≪≫ G.mapIso t ≪≫ G.mapBiproduct T
  have ex : ∃ i, r.i ≫ b.hom ≫ biproduct.π (G.obj ∘ T) i ≠ 0 := by
    by_contra! h
    have z : r.i ≫ b.hom = 0 := by
      apply biproduct.hom_ext
      intro i
      simpa only [Category.assoc, zero_comp] using h i
    apply id_nonzero K
    simpa [r.retract] using congrArg (fun f => f ≫ b.inv ≫ r.r) z
  obtain ⟨i,hi⟩ := ex
  have h : O X.obj (T i) := ⟨R,hr,⟨⟨biproduct.ι T i ≫ t.inv,
    t.hom ≫ biproduct.π T i, by simp⟩⟩⟩
  let : Simple (T i) := hT i
  let : Simple ((G.obj ∘ T) i) := orbit_simple F E X J e a h
  let := isIso_of_hom_simple hi
  exact ⟨T i,hT i,h,⟨asIso (r.i ≫ b.hom ≫ biproduct.π (G.obj ∘ T) i)⟩⟩

end CatLib.Frobenius.LocalBlock
