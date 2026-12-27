/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R4638.
-/
module

public import CatLib.TensorCategory.Center.Rex
public import CatLib.FusionCategory.Center.UnitHalfBraiding

/-! # Lifting right exact functors to the center by density

The half-braidings on generators extend as isomorphisms of right exact
functors. Epimorphic covers then give their naturality and hexagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.IsRexDense
open CategoryTheory Limits MonoidalCategory TensorIdentityAut
set_option backward.isDefEq.respectTransparency false
universe v u
variable {k : Type*} [Field k]
    {X : Type*} [Category* X] {P M : Type (v + 1)} [Category.{v} P] [Category.{v} M]
    [Preadditive M] [Linear k M] [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M]
    [Preadditive P] [Linear k P] {U : X ⥤ P}
    {F : P ⥤ M} {G : X ⥤ Center M}

theorem exists_centerLift (d : IsRexDense k U)
    (ab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hm : IsRightExactBilinear k (curriedTensor M))
    (hf : IsRightExactLinear k F) (e : U ⋙ F ≅ G ⋙ Center.forget M) :
    ∃ H : P ⥤ Center M, IsRightExactLinear k H ∧ H ⋙ Center.forget M = F ∧
      Nonempty (U ⋙ H ≅ G) := by
  let b (x : X) : HalfBraiding (F.obj (U.obj x)) := transportHalfBraiding (G.obj x).2 (e.app x).symm
  have comm {x y : X} (g : x ⟶ y) (V : M) :
      F.map (U.map g) ▷ V ≫ ((b y).β V).hom = ((b x).β V).hom ≫ V ◁ F.map (U.map g) := by
    have n : F.map (U.map g) ≫ e.hom.app y = e.hom.app x ≫ (G.map g).f := e.hom.naturality g
    have n' : (G.map g).f ≫ e.inv.app y = e.inv.app x ≫ F.map (U.map g) := e.inv.naturality g
    simp only [b, transportHalfBraiding, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
    rw [← comp_whiskerRight_assoc, n, comp_whiskerRight_assoc, reassoc_of% ((G.map g).comm V),
      ← whiskerLeft_comp, n', whiskerLeft_comp]
  choose c hc using fun V : M => d.exists_natIso ab
    (F := F ⋙ tensorRight V) (G := F ⋙ tensorLeft V)
    (hf.comp (hm.2 V)) (hf.comp (hm.1 V))
    (fun x => (b x).β V) (fun g => comm g V)
  let ψ (Y : P) (V : M) : F.obj Y ⊗ V ⟶ V ⊗ F.obj Y := (c V).hom.app Y
  have hψ {Y Z : P} (f : Y ⟶ Z) (V : M) :
      F.map f ▷ V ≫ ψ Z V = ψ Y V ≫ V ◁ F.map f := (c V).hom.naturality f
  have hb (x : X) (V : M) : ψ (U.obj x) V = ((b x).β V).hom := hc V x
  have epi {Y Z : P} (p : Y ⟶ Z) [Epi p] (V : M) : Epi (F.map p ▷ V) := by
    have := (hf.comp (hm.2 V)).preservesEpimorphisms
    exact (F ⋙ tensorRight V).map_epi p
  let B (Y : P) : HalfBraiding (F.obj Y) := by
    let x := (d.1 Y).choose
    let p := (d.1 Y).choose_spec.choose
    have hp : Epi p := (d.1 Y).choose_spec.choose_spec
    refine ⟨fun V => (c V).app Y, fun V W => ?_, fun {V W} g => ?_⟩
    · change ψ Y (V ⊗ W) = (α_ _ _ _).inv ≫ ψ Y V ▷ W ≫ (α_ _ _ _).hom ≫
        V ◁ ψ Y W ≫ (α_ _ _ _).inv
      have := epi p (V ⊗ W)
      rw [← cancel_epi (F.map p ▷ (V ⊗ W)), hψ, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc, hψ, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hψ, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_right, hb, hb, hb, (b x).monoidal]
      simp only [Category.assoc]
      rfl
    · change F.obj Y ◁ g ≫ ψ Y W = ψ Y V ≫ g ▷ F.obj Y
      have := epi p V
      rw [← cancel_epi (F.map p ▷ V), ← whisker_exchange_assoc, hψ, reassoc_of% (hψ p V),
        whisker_exchange, hb, hb, ← Category.assoc, (b x).naturality g, Category.assoc]
  let H : P ⥤ Center M :=
    { obj := fun Y => ⟨F.obj Y, B Y⟩
      map := fun f => ⟨F.map f, hψ f⟩
      map_id := fun Y => Center.ext _ _ (F.map_id Y)
      map_comp := fun f g => Center.ext _ _ (F.map_comp f g) }
  have : HasFiniteColimits M := by obtain ⟨a, rfl⟩ := ab; infer_instance
  have : ReflectsFiniteColimits (Center.forget M) := (finiteColimits_center hm).2.2.1
  have : PreservesFiniteColimits (H ⋙ Center.forget M) := hf.2.2
  have add : H.Additive := ⟨fun {_ _ f g} => Center.ext _ _ hf.1.map_add⟩
  have lin : H.Linear k := ⟨fun f r => Center.ext _ _ (hf.2.1.map_smul f r)⟩
  let j (x : X) : H.obj (U.obj x) ⟶ G.obj x :=
    ⟨e.hom.app x, fun V => by
      change _ = ψ (U.obj x) V ≫ _
      rw [hb]
      simp [b, transportHalfBraiding, ← whiskerLeft_comp]
      erw [MonoidalCategory.whiskerLeft_id, Category.comp_id]⟩
  have iso (x : X) : IsIso (j x).f := (e.app x).isIso_hom
  exact ⟨H, ⟨add, lin, preservesFiniteColimits_of_reflects_of_preserves H (Center.forget M)⟩,
    rfl, ⟨NatIso.ofComponents (fun x => Center.isoMk (j x))
      (fun g => Center.ext _ _ (e.hom.naturality g))⟩⟩

end CatLib.TensorCategory.IsRexDense
