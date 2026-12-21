/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:16:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Serre
public import CatLib.TensorCategory.Module.ModuleFunctorAdjoints
public import CatLib.TensorCategory.Module.MoritaSecondDual

/-! # Constructing the relative Serre functor from the action -/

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

include ex in
theorem exists_right (m : M) : (functor (h m)).IsLeftAdjoint := by
  let := regularLinearModuleCategory k (C := C)
  let U := moduleFunctor (h m)
  let : U.toFunctor.Additive := inferInstanceAs (functor (h m)).Additive
  let : U.toFunctor.Linear k := inferInstanceAs ((functor (h m)).Linear k)
  exact (moduleFunctor_hasAdjoints k ex U).2

def second (m : M) : C ⥤ M :=
  let := exists_right h ex m
  (functor (h m)).rightAdjoint

def adjunction (m : M) : functor (h m) ⊣ second h ex m :=
  let := exists_right h ex m
  Adjunction.ofIsLeftAdjoint _

def obj (m : M) := (second h ex m).obj (𝟙_ C)

def pairing (m n : M) : (n ⟶ obj h ex m) ≃ (H m n ⟶ 𝟙_ C) :=
  ((adjunction h ex m).homEquiv n _).symm

theorem pairing_post {m n l : M} (u : l ⟶ obj h ex m) (f : n ⟶ l) :
    pairing h ex m n (f ≫ u) = (functor (h m)).map f ≫ pairing h ex m l u :=
  (adjunction h ex m).homEquiv_naturality_left_symm f u

def trace (m : M) := pairing h ex m _ (𝟙 _)

def map {m n : M} (f : m ⟶ n) : obj h ex m ⟶ obj h ex n :=
  (pairing h ex n _).symm (precompose (h m _) (h n _) f ≫ trace h ex m)

theorem pairing_pre {m n l : M} (u : l ⟶ obj h ex m) (f : m ⟶ n) :
    pairing h ex n l (u ≫ map h ex f) =
      precompose (h m _) (h n _) f ≫ pairing h ex m l u := by
  have e : (functor (h n)).map u ≫ precompose (h m _) (h n _) f =
      precompose (h m _) (h n _) f ≫ (functor (h m)).map u :=
    ((integrand h (𝟭 M)).map f.op).naturality u
  rw [pairing_post,map,Equiv.apply_symm_apply,← assoc,e,assoc,trace,← pairing_post, comp_id]

def relative : M ⥤ M where
  obj := obj h ex
  map f := map h ex f
  map_id m := by
    apply (pairing h ex m _).injective
    have e : precompose (h m (obj h ex m)) (h m _) (𝟙 m) = 𝟙 _ :=
      (sourceFunctor (fun x => h x (obj h ex m))).map_id (Opposite.op m)
    rw [map,Equiv.apply_symm_apply,e,id_comp]
    rfl
  map_comp {m n l} f g := by
    apply (pairing h ex l _).injective
    have e : precompose (h m (obj h ex m)) (h l _) (f ≫ g) =
        precompose (h n _) (h l _) g ≫ precompose (h m _) (h n _) f :=
      (sourceFunctor (fun x => h x (obj h ex m))).map_comp g.op f.op
    rw [pairing_pre,map,map,Equiv.apply_symm_apply,Equiv.apply_symm_apply,e,assoc]

def asInternal (m n : M) : ModuleInternalHom C n (obj h ex m) ((H m n)ᘁ) where
  homEquiv {X} :=
    ((Iso.refl X).homCongr (λ_ ((H m n)ᘁ)).symm).trans <|
    (tensorRightHomEquiv X (H m n) ((H m n)ᘁ) (𝟙_ C)).symm.trans <|
    ((lineator (h m) X n).homCongr (Iso.refl (𝟙_ C))).trans <|
    (pairing h ex m (X ⊙ₗ n)).symm
  homEquiv_comp {X Y} f g := by
    let r (X : C) := tensorRightHomEquiv X (H m n) ((H m n)ᘁ) (𝟙_ C)
    let t (X : C) := lineator (h m) X n
    apply (pairing h ex m (X ⊙ₗ n)).injective
    change pairing h ex m _ ((pairing h ex m _).symm
      ((t X).inv ≫ (r X).symm (𝟙 _ ≫ (f ≫ g) ≫ (λ_ _).inv) ≫ 𝟙 _)) =
      pairing h ex m _ (f ⊵ₗ n ≫ (pairing h ex m _).symm
        ((t Y).inv ≫ (r Y).symm (𝟙 _ ≫ g ≫ (λ_ _).inv) ≫ 𝟙 _))
    rw [Equiv.apply_symm_apply,pairing_post,Equiv.apply_symm_apply,id_comp,id_comp,
      comp_id,comp_id,assoc f,tensorRightHomEquiv_symm_naturality]
    have p : f ▷ H m n ≫ (t Y).hom =
        (t X).hom ≫ (functor (h m)).map (f ⊵ₗ n) := by
      let := lax (h m)
      exact Functor.LaxLeftLinear.μₗ_naturality_left (functor (h m)) f n
    apply (cancel_epi (t X).hom).mp
    erw [Iso.hom_inv_id_assoc,← assoc (t X).hom,← p,assoc (f ▷ _),Iso.hom_inv_id_assoc]

def duality (m n : M) : (H m n)ᘁ ≅ H n ((relative h ex).obj m) :=
  (asInternal h ex m n).uniqueUpToIso (h n _)

theorem duality_spec {m n : M} {X : C} (g : X ⟶ H n (obj h ex m)) :
    (asInternal h ex m n).homEquiv (g ≫ (duality h ex m n).inv) = (h n _).homEquiv g := by
  rw [Functor.RepresentableBy.homEquiv_comp]
  change _ ⊵ₗ n ≫ (asInternal h ex m n).homEquiv
    ((asInternal h ex m n).homEquiv.symm ((h n _).homEquiv (𝟙 _))) = _
  rw [Equiv.apply_symm_apply]
  exact ((h n _).homEquiv_eq g).symm

theorem duality_component {m n : M} {X : C} (u : X ⊙ₗ n ⟶ obj h ex m) :
    (lineator (h m) X n).hom ≫ pairing h ex m _ u =
      (tensorRightHomEquiv X (H m n) ((H m n)ᘁ) (𝟙_ C)).symm
        ((actingHomEquiv (h n _) X).symm u ≫ (duality h ex m n).inv ≫ (λ_ _).inv) := by
  let g := (actingHomEquiv (h n _) X).symm u
  have w : (asInternal h ex m n).homEquiv (g ≫ (duality h ex m n).inv) = u :=
    (duality_spec h ex g).trans ((actingHomEquiv (h n _) X).apply_symm_apply u)
  have t := congrArg (pairing h ex m (X ⊙ₗ n)) w
  change pairing h ex m _ ((pairing h ex m _).symm
    ((lineator (h m) X n).inv ≫ (tensorRightHomEquiv X (H m n) ((H m n)ᘁ) (𝟙_ C)).symm
      (𝟙 _ ≫ (g ≫ (duality h ex m n).inv) ≫ (λ_ _).inv) ≫ 𝟙 _)) = _ at t
  rw [Equiv.apply_symm_apply,id_comp,comp_id,assoc g] at t
  rw [← t,Iso.hom_inv_id_assoc]

omit [FiniteAbelianCategory k M] in
theorem transpose_linear {m n : M} {X : C} (f : X ⊙ₗ m ⟶ n) :
    (actingHomLinearEquiv k (h m n) X).symm f = (actingHomEquiv (h m n) X).symm f := by
  apply (actingHomEquiv (h m n) X).injective
  rw [Equiv.apply_symm_apply]
  refine ((h m n).homEquiv_eq _).trans ?_
  exact (actingHomLinearEquiv k (h m n) X).apply_symm_apply f

theorem duality_eq (m n : M) (u : n ⟶ obj h ex m) :
    serreDuality h (duality h ex) m n u = pairing h ex m n u := by
  let g := (actingHomLinearEquiv k (h n _) (𝟙_ C)).symm (((λₗ[C] n).hom ≫ u) ≫ 𝟙 _)
  change (((λ_ (H m n)).inv ≫ (tensorRightHomEquiv (𝟙_ C) (H m n) ((H m n)ᘁ) (𝟙_ C)).symm
    ((𝟙 _ ≫ g) ≫ (duality h ex m n).inv ≫ (λ_ _).inv)) ≫ 𝟙 _) = _
  rw [id_comp,comp_id]
  unfold g
  rw [comp_id,transpose_linear,← duality_component,pairing_post]
  have p : (λ_ (H m n)).hom =
      (lineator (h m) (𝟙_ C) n).hom ≫ (functor (h m)).map (λₗ[C] n).hom := by
    let := lax (h m)
    exact Functor.LaxLeftLinear.μₗ_unitality (C := C) (functor (h m)) n
  rw [← assoc (lineator _ _ _).hom,← p,Iso.inv_hom_id_assoc]

theorem pair_eq {m n : M} (u : n ⟶ obj h ex m) (X : C) (f : X ⊙ₗ m ⟶ n) :
    pair h (duality h ex) u X f =
      (actingHomEquiv (h m n) X).symm f ≫ pairing h ex m n u := by
  change (actingHomLinearEquiv k (h m n) X).symm f ≫ serreDuality h (duality h ex) m n u = _
  rw [transpose_linear,duality_eq]

theorem natural : SerreNaturality h (duality h ex) where
  post {m n l} u f {T} g := by
    rw [pair_eq,pair_eq,pairing_post,← assoc]
    congr 1
    apply (actingHomEquiv (h m l) T).injective
    rw [Equiv.apply_symm_apply,homEquiv_postcompose,Equiv.apply_symm_apply]
  pre {m n l} u f {T} g := by
    rw [pair_eq,pair_eq]
    change _ ≫ pairing h ex n l (u ≫ map h ex f) = _
    rw [pairing_pre,← assoc]
    congr 1
    apply (actingHomEquiv (h m l) T).injective
    rw [homEquiv_precompose,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl

end CatLib.ActionEnd.Serre
