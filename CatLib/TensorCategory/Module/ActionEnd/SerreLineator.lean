/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:21:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.RelativeSerre
public import CatLib.TensorCategory.Module.AdjointLineator

/-! # The twisted tensor comparison for relative Serre duality -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Serre
open CategoryTheory MonoidalCategory MonoidalLeftAction Category ModuleInternalHom
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    (ex : IsExactModuleAction C M)
attribute [local instance] additiveRight


open Functor.LaxLeftLinear Functor.LeftLinear FusionCenter

def secondIso (X : C) (m : M) : X ⊙ₗ obj h ex m ≅ (second h ex m).obj X := by
  letI : (functor (h m)).LeftLinear C := (moduleFunctor (h m)).linear
  letI := ModuleAdjunction.rightAdjointLinear (C := C) (adjunction h ex m)
  exact asIso (μₗ (second h ex m) X (𝟙_ C)) ≪≫ (second h ex m).mapIso (ρ_ X)

def liftPair (X : C) (m n : M) : (n ⟶ X ⊙ₗ obj h ex m) ≃ (H m n ⟶ X) :=
  ((Iso.refl n).homCongr (secondIso h ex X m)).trans
    ((adjunction h ex m).homEquiv n X).symm

theorem liftPair_def {X : C} {m n : M} (u : n ⟶ X ⊙ₗ obj h ex m) :
    liftPair h ex X m n u =
      (functor (h m)).map u ≫ (lineator (h m) X (obj h ex m)).inv ≫
        X ◁ trace h ex m ≫ (ρ_ X).hom := by
  let : (functor (h m)).LeftLinear C := (moduleFunctor (h m)).linear
  let a := adjunction h ex m
  let F := functor (h m)
  have e : F.map ((second h ex m).map (ρ_ X).hom) ≫ a.counit.app X =
      a.counit.app (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom := a.counit.naturality (ρ_ X).hom
  have t : trace h ex m = a.counit.app (𝟙_ C) := by
    change (a.homEquiv _ _).symm (𝟙 _) = _
    rw [Adjunction.homEquiv_counit,CategoryTheory.Functor.map_id,id_comp]
  change F.map (𝟙 _ ≫ u ≫ ModuleAdjunction.lineator a X (𝟙_ C) ≫
    (second h ex m).map (ρ_ X).hom) ≫ a.counit.app X = _
  simp only [id_comp,Functor.map_comp,assoc]
  erw [e,ModuleAdjunction.lineator_counit_assoc,t]
  have d : Functor.OplaxLeftLinear.δₗ F X (obj h ex m) =
      (lineator (h m) X (obj h ex m)).inv := by
    apply (cancel_epi (lineator (h m) X (obj h ex m)).hom).mp
    rw [Iso.hom_inv_id]
    exact μₗ_comp_δₗ F X _
  erw [d]
  rfl

theorem liftPair_action {X Y : C} {m n : M} (w : n ⟶ obj h ex m) (f : X ⟶ Y) :
    (lineator (h m) X n).hom ≫ liftPair h ex Y m _ (X ⊴ₗ w ≫ f ⊵ₗ obj h ex m) =
      X ◁ pairing h ex m n w ≫ (ρ_ X).hom ≫ f := by
  let := lax (h m)
  have e : (lineator (h m) X n).hom ≫ (functor (h m)).map (X ⊴ₗ w ≫ f ⊵ₗ obj h ex m) =
      X ◁ (functor (h m)).map w ≫ f ▷ H m (obj h ex m) ≫ (lineator (h m) Y _).hom := by
    rw [Functor.map_comp]
    have r : X ◁ (functor (h m)).map w ≫ (lineator (h m) X _).hom =
        (lineator (h m) X n).hom ≫ (functor (h m)).map (X ⊴ₗ w) :=
      μₗ_naturality_right (functor (h m)) X w
    have l : f ▷ H m (obj h ex m) ≫ (lineator (h m) Y _).hom =
        (lineator (h m) X _).hom ≫ (functor (h m)).map (f ⊵ₗ obj h ex m) :=
      μₗ_naturality_left (functor (h m)) f _
    rw [l,← assoc,← r,assoc]
  have t : pairing h ex m n w = (functor (h m)).map w ≫ trace h ex m := by
    rw [trace,← pairing_post,comp_id]
  rw [liftPair_def,← assoc,e,assoc,assoc,Iso.hom_inv_id_assoc,t,whiskerLeft_comp,assoc]
  rw [← whisker_exchange_assoc,rightUnitor_naturality]


omit [FiniteAbelianCategory k M] [Abelian M] [Linear k M] [LinearModuleCategory C M k] in
theorem actSource_transpose {X T : C} {m n : M} (a : T ⊙ₗ (X ⊙ₗ m) ⟶ n) :
    (actingHomEquiv (h (X ⊙ₗ m) n) T).symm a ≫ ((h m n).actSourceIso X (Xᘁ) (h _ n)).hom =
      tensorRightHomEquiv T X (Xᘁ) (H m n)
        ((actingHomEquiv (h m n) _).symm ((αₗ T X m).hom ≫ a)) := by
  let r := (h m n).actSource X (Xᘁ)
  let g := (actingHomEquiv (h (X ⊙ₗ m) n) T).symm a
  apply r.homEquiv.injective
  rw [Functor.RepresentableBy.homEquiv_comp]
  change g ⊵ₗ (X ⊙ₗ m) ≫ r.homEquiv (r.homEquiv.symm ((h _ n).homEquiv (𝟙 _))) =
    (αₗ T X m).inv ≫ (h m n).homEquiv ((tensorRightHomEquiv T X (Xᘁ) _).symm
      (tensorRightHomEquiv T X (Xᘁ) _ _)) ≫ 𝟙 _
  rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply,comp_id]
  erw [Equiv.apply_symm_apply (actingHomEquiv (h m n) _),Iso.inv_hom_id_assoc]
  exact ((h _ n).homEquiv_eq g).symm.trans ((actingHomEquiv (h _ n) T).apply_symm_apply a)


omit [FiniteAbelianCategory k M] [Abelian M] [Linear k M] [LinearModuleCategory C M k] in
theorem actSource_post (X : C) (m : M) {n l : M} (f : n ⟶ l) :
    (functor (h (X ⊙ₗ m))).map f ≫ ((h m l).actSourceIso X (Xᘁ) (h _ l)).hom =
      ((h m n).actSourceIso X (Xᘁ) (h _ n)).hom ≫ (functor (h m)).map f ▷ (Xᘁ) := by
  let a := (h (X ⊙ₗ m) n).eval
  have e := actSource_transpose h (a ≫ f)
  have d := actSource_transpose h a
  have t : (actingHomEquiv (h (X ⊙ₗ m) n) _).symm a = 𝟙 _ :=
    (actingHomEquiv (h (X ⊙ₗ m) n) _).symm_apply_apply _
  rw [t,id_comp] at d
  refine e.trans ?_
  rw [d,← tensorRightHomEquiv_naturality]
  congr 1
  apply (actingHomEquiv (h m l) _).injective
  rw [Equiv.apply_symm_apply,homEquiv_postcompose,Equiv.apply_symm_apply,assoc]

def bend (X Y : C) : (Y ⟶ (doubleDual C).obj X) ≃ (Y ⊗ Xᘁ ⟶ 𝟙_ C) :=
  ((Iso.refl Y).homCongr (λ_ ((Xᘁ)ᘁ)).symm).trans
    (tensorRightHomEquiv Y (Xᘁ) ((Xᘁ)ᘁ) (𝟙_ C)).symm

theorem bend_eq {X Y : C} (q : Y ⟶ (doubleDual C).obj X) :
    bend X Y q = q ▷ (Xᘁ) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) := by
  apply (tensorRightHomEquiv Y (Xᘁ) ((Xᘁ)ᘁ) (𝟙_ C)).injective
  change (tensorRightHomEquiv Y (Xᘁ) ((Xᘁ)ᘁ) (𝟙_ C)) ((tensorRightHomEquiv Y (Xᘁ) ((Xᘁ)ᘁ) (𝟙_ C)).symm
    (𝟙 _ ≫ q ≫ (λ_ ((Xᘁ)ᘁ)).inv)) = _
  erw [Equiv.apply_symm_apply,id_comp,tensorRightHomEquiv_whiskerRight_comp_evaluation]

def twistEquiv (X : C) (m n : M) :
    (n ⟶ (doubleDual C).obj X ⊙ₗ obj h ex m) ≃ (n ⟶ obj h ex (X ⊙ₗ m)) :=
  (liftPair h ex _ m n).trans <| (bend X (H m n)).trans <|
    (((h m n).actSourceIso X (Xᘁ) (h _ n)).symm.homCongr (Iso.refl _)).trans
      (pairing h ex _ _).symm

theorem twistEquiv_eq {X : C} {m n : M} (u : n ⟶ (doubleDual C).obj X ⊙ₗ obj h ex m) :
    pairing h ex (X ⊙ₗ m) n (twistEquiv h ex X m n u) =
      ((h m n).actSourceIso X (Xᘁ) (h _ n)).hom ≫
        liftPair h ex _ m n u ▷ (Xᘁ) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) := by
  change pairing h ex _ _ ((pairing h ex _ _).symm
    (((h m n).actSourceIso X (Xᘁ) (h _ n)).hom ≫ bend X _ (liftPair h ex _ m n u) ≫ 𝟙 _)) = _
  rw [Equiv.apply_symm_apply,comp_id,bend_eq]

theorem twist_natural {X : C} {m n l : M} (f : l ⟶ n) (u : n ⟶ (doubleDual C).obj X ⊙ₗ obj h ex m) :
    twistEquiv h ex X m l (f ≫ u) = f ≫ twistEquiv h ex X m n u := by
  apply (pairing h ex _ _).injective
  rw [pairing_post,twistEquiv_eq,twistEquiv_eq,← assoc _ _ (_ ▷ _ ≫ _),actSource_post,
    liftPair_def,liftPair_def,Functor.map_comp,assoc,assoc,comp_whiskerRight,assoc]

def twist (X : C) (m : M) : (doubleDual C).obj X ⊙ₗ obj h ex m ≅ obj h ex (X ⊙ₗ m) :=
  Yoneda.ext _ _ (fun {_} => twistEquiv h ex X m _) (fun {_} => (twistEquiv h ex X m _).symm)
    (fun _ => Equiv.symm_apply_apply _ _) (fun _ => Equiv.apply_symm_apply _ _)
    (fun f g => twist_natural h ex f g)

theorem twist_hom {X : C} {m n : M} (u : n ⟶ (doubleDual C).obj X ⊙ₗ obj h ex m) :
    u ≫ (twist h ex X m).hom = twistEquiv h ex X m n u := by
  change u ≫ twistEquiv h ex X m _ (𝟙 _) = _
  rw [← twist_natural,comp_id]


omit [FiniteAbelianCategory k M] [Abelian M] [Linear k M] [LinearModuleCategory C M k] in
theorem actTarget_transpose {X T U : C} {m n : M} (b : T ⊗ X ⟶ X ⊗ U) (g : U ⊙ₗ m ⟶ n) :
    (actingHomEquiv (h m (X ⊙ₗ n)) (T ⊗ X)).symm
      (b ⊵ₗ m ≫ (αₗ X U m).hom ≫ X ⊴ₗ g) =
      b ≫ X ◁ (actingHomEquiv (h m n) U).symm g ≫ (lineator (h m) X n).hom := by
  let t := (actingHomEquiv (h m n) U).symm g
  have e : t ⊵ₗ m ≫ (h m n).eval = g :=
    ((h m n).homEquiv_eq t).symm.trans ((actingHomEquiv (h m n) U).apply_symm_apply g)
  apply (actingHomEquiv (h m _) _).injective
  rw [Equiv.apply_symm_apply]
  refine Eq.trans ?_ ((h m _).homEquiv_eq _).symm
  change _ = (b ≫ X ◁ t ≫ _) ⊵ₗ m ≫ (h m (X ⊙ₗ n)).eval
  simp [lineator_eval,← actionHomRight_comp,e]

theorem twist_pair {X T U : C} {m n : M} (p : PivotalStructure C) (u : n ⟶ obj h ex m)
    (b : T ⊗ X ⟶ X ⊗ U) (g : U ⊙ₗ m ⟶ n) :
    pair h (duality h ex) (m := X ⊙ₗ m) (n := X ⊙ₗ n)
      (X ⊴ₗ u ≫ p.iso.hom.app X ⊵ₗ obj h ex m ≫ (twist h ex X m).hom) T
      ((αₗ T X m).inv ≫ b ⊵ₗ m ≫ (αₗ X U m).hom ≫ X ⊴ₗ g) =
    closeStrand (η_ X (Xᘁ)) (pivotalCap p X)
      (b ≫ X ◁ pair h (duality h ex) u U g ≫ (ρ_ X).hom) := by
  rw [pair_eq,pair_eq,← assoc (X ⊴ₗ u),twist_hom,twistEquiv_eq,← assoc,
    actSource_transpose,Iso.hom_inv_id_assoc,actTarget_transpose,← assoc (tensorRightHomEquiv _ _ _ _ _),
    ← tensorRightHomEquiv_naturality,assoc,assoc,liftPair_action]
  unfold closeStrand pivotalCap
  dsimp [tensorRightHomEquiv]
  monoidal

/-- The tensor comparison (5.3) and its pairing identity, constructed from exactness. -/
def twisted (p : PivotalStructure C) : SerreLineator h (duality h ex) p where
  iso := twist h ex
  pairing _ _ _ _ _ := twist_pair h ex p

/-- Definition 5.6 gives a compatible internal trace with no extra duality or
lineator data required of the module category. -/
theorem pivotal_trace (p : PivotalStructure C) (j : 𝟭 M ≅ relative h ex)
    (hj : IsPivotal h (duality h ex) j (twisted h ex p)) :
    (serreTrace h (duality h ex) (natural h ex) j).Compatible p :=
  compatible_of_pivotal _ _ _ _ _ hj

end CatLib.ActionEnd.Serre
