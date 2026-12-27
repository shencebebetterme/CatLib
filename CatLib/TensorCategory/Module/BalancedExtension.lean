/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:19:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedChange

/-!
# Extending a balancing across a monoidal equivalence

A balancing for restricted actions determines one for the original actions.
We conjugate by a representative of each acting object, then test all
coherence diagrams on the representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (e : A ⥤ B) [e.Monoidal] [e.IsEquivalence] {M N E : Type*}
    [Category* M] [Category* N] [Category* E] [MonoidalRightAction B M] [MonoidalLeftAction B N]
    (R : letI := right e M; letI := action e N; BalancedBifunctor A M N E)

local instance isoPair {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n')
    [IsIso f] [IsIso g] : IsIso (f ×ₘ g) :=
  ⟨⟨inv f ×ₘ inv g, by simp, by simp⟩⟩

section
abbrev pair : M × N ⥤ E := by
  letI := right e M
  letI := action e N
  exact R.toFunctor

local notation "F" => pair e R

def baseMove (m : M) (U : A) (n : N) : (F).obj (m ⊙ᵣ e.obj U,n) ≅ (F).obj (m,e.obj U ⊙ₗ n) := by
  letI := right e M
  letI := action e N
  exact R.balance m U n

omit [e.IsEquivalence] in
@[reassoc] private theorem pair_comp {m m' m'' : M} {n n' n'' : N}
    (f : m ⟶ m') (g : n ⟶ n') (h : m' ⟶ m'') (t : n' ⟶ n'') :
    (F).map (f ×ₘ g) ≫ (F).map (h ×ₘ t) = (F).map ((f ≫ h) ×ₘ (g ≫ t)) :=
  ((F).map_comp (f ×ₘ g) (h ×ₘ t)).symm

def move (m : M) (X : B) (n : N) : (F).obj (m ⊙ᵣ X,n) ≅ (F).obj (m,X ⊙ₗ n) := by
  let i := e.objObjPreimageIso X
  exact asIso ((F).map ((𝟙 m ⊙ᵣₘ i.inv) ×ₘ 𝟙 n)) ≪≫ baseMove e R m (e.objPreimage X) n ≪≫
    asIso ((F).map (𝟙 m ×ₘ (i.hom ⊙ₗₘ 𝟙 n)))

@[reassoc] theorem move_from_image {m m' : M} {U : A} {X : B} {n n' : N}
    (f : m ⟶ m') (g : e.obj U ⟶ X) (h : n ⟶ n') :
    (F).map ((f ⊙ᵣₘ g) ×ₘ h) ≫ (move e R m' X n').hom =
      (baseMove e R m U n).hom ≫ (F).map (f ×ₘ (g ⊙ₗₘ h)) := by
  let i := e.objObjPreimageIso X
  obtain ⟨a,ha⟩ := e.map_surjective (g ≫ i.inv)
  have nat : (F).map ((f ⊙ᵣₘ e.map a) ×ₘ h) ≫ (baseMove e R m' (e.objPreimage X) n').hom =
      (baseMove e R m U n).hom ≫ (F).map (f ×ₘ (e.map a ⊙ₗₘ h)) := by
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def]
    let := right e M
    let := action e N
    exact R.naturality f a h
  dsimp only [move, Iso.trans_hom, asIso_hom]
  rw [pair_comp_assoc, ← MonoidalRightAction.actionHom_comp, Category.comp_id,
    Category.comp_id, ← ha, ← Category.assoc, nat, Category.assoc, pair_comp,
    ← MonoidalLeftAction.actionHom_comp, Category.comp_id, Category.comp_id, ha,
    Category.assoc, i.inv_hom_id, Category.comp_id]

theorem move_naturality {m m' : M} {X Y : B} {n n' : N}
    (f : m ⟶ m') (g : X ⟶ Y) (h : n ⟶ n') :
    (F).map ((f ⊙ᵣₘ g) ×ₘ h) ≫ (move e R m' Y n').hom =
      (move e R m X n).hom ≫ (F).map (f ×ₘ (g ⊙ₗₘ h)) := by
  let i := e.objObjPreimageIso X
  apply (cancel_epi ((F).map ((𝟙 m ⊙ᵣₘ i.hom) ×ₘ 𝟙 n))).mp
  rw [pair_comp_assoc, ← MonoidalRightAction.actionHom_comp, Category.id_comp,
    Category.id_comp, move_from_image, move_from_image_assoc, pair_comp,
    ← MonoidalLeftAction.actionHom_comp, Category.id_comp, Category.id_comp]

theorem move_assoc (m : M) (X Y : B) (n : N) :
    (F).map ((αᵣ m X Y).hom ×ₘ 𝟙 n) ≫ (move e R (m ⊙ᵣ X) Y n).hom ≫
      (move e R m X (Y ⊙ₗ n)).hom =
    (move e R m (X ⊗ Y) n).hom ≫ (F).map (𝟙 m ×ₘ (αₗ X Y n).hom) := by
  let U := e.objPreimage X
  let V := e.objPreimage Y
  let i := e.objObjPreimageIso X
  let j := e.objObjPreimageIso Y
  let f := δ e U V ≫ (i.hom ⊗ₘ j.hom)
  have a : (F).map (((𝟙 m ⊙ᵣₘ δ e U V) ≫ (αᵣ m (e.obj U) (e.obj V)).hom) ×ₘ 𝟙 n) ≫
      (baseMove e R (m ⊙ᵣ e.obj U) V n).hom ≫ (baseMove e R m U (e.obj V ⊙ₗ n)).hom =
      (baseMove e R m (U ⊗ V) n).hom ≫
        (F).map (𝟙 m ×ₘ ((δ e U V ⊙ₗₘ 𝟙 n) ≫ (αₗ (e.obj U) (e.obj V) n).hom)) := by
    rw [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id]
    let := right e M
    let := action e N
    exact R.associativity m U V n
  apply (cancel_epi ((F).map ((𝟙 m ⊙ᵣₘ f) ×ₘ 𝟙 n))).mp
  dsimp only [f]
  rw [pair_comp_assoc,Category.id_comp,move_from_image_assoc,pair_comp,Category.id_comp,
    show (𝟙 m ⊙ᵣₘ δ e U V ≫ (i.hom ⊗ₘ j.hom)) =
      (𝟙 m ⊙ᵣₘ δ e U V) ≫ (𝟙 m ⊙ᵣₘ (i.hom ⊗ₘ j.hom)) by
        rw [← MonoidalRightAction.actionHom_comp, Category.id_comp],
    show (δ e U V ≫ (i.hom ⊗ₘ j.hom) ⊙ₗₘ 𝟙 n) =
      (δ e U V ⊙ₗₘ 𝟙 n) ≫ ((i.hom ⊗ₘ j.hom) ⊙ₗₘ 𝟙 n) by
        rw [← MonoidalLeftAction.actionHom_comp, Category.id_comp],
    Category.assoc,MonoidalRightAction.actionAssocIso_hom_naturality,
    ← Category.assoc (𝟙 m ⊙ᵣₘ δ e U V),
    Category.assoc (δ e U V ⊙ₗₘ 𝟙 n),MonoidalLeftAction.actionAssocIso_hom_naturality,
    ← Category.assoc (δ e U V ⊙ₗₘ 𝟙 n)]
  have b := move_from_image e R (𝟙 m ⊙ᵣₘ i.hom) j.hom (𝟙 n)
  have c := move_from_image e R (𝟙 m) i.hom (j.hom ⊙ₗₘ 𝟙 n)
  have d := pair_comp e R ((𝟙 m ⊙ᵣₘ δ e U V) ≫ (αᵣ m (e.obj U) (e.obj V)).hom)
    (𝟙 n) ((𝟙 m ⊙ᵣₘ i.hom) ⊙ᵣₘ j.hom) (𝟙 n)
  rw [Category.id_comp] at d
  rw [← d, Category.assoc, reassoc_of% b, c, reassoc_of% a, Category.assoc, pair_comp, Category.id_comp]
  rw [Category.assoc (δ e U V ⊙ₗₘ 𝟙 n)]

theorem move_unit (m : M) (n : N) :
    (move e R m (𝟙_ B) n).hom ≫ (F).map (𝟙 m ×ₘ (λₗ[B] n).hom) =
      (F).map ((ρᵣ[B] m).hom ×ₘ 𝟙 n) := by
  apply (cancel_epi ((F).map ((𝟙 m ⊙ᵣₘ η e) ×ₘ 𝟙 n))).mp
  rw [move_from_image_assoc, pair_comp, pair_comp, Category.id_comp, Category.id_comp,
    MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id]
  let := right e M
  let := action e N
  exact R.unit m n

/-- Extend the balancing while preserving the underlying bifunctor. -/
def extendPair : BalancedBifunctor B M N E where
  toFunctor := F
  balance := move e R
  naturality := move_naturality e R
  associativity := move_assoc e R
  unit := move_unit e R

theorem move_image (m : M) (U : A) (n : N) :
    (move e R m (e.obj U) n).hom = (baseMove e R m U n).hom := by
  have h := move_from_image e R (𝟙 m) (U := U) (𝟙 _) (𝟙 n)
  rw [MonoidalRightAction.id_actionHom,MonoidalRightAction.actionHomRight_id,
    MonoidalLeftAction.actionHom_id,MonoidalLeftAction.id_actionHomLeft] at h
  erw [(F).map_id (m ⊙ᵣ e.obj U,n), (F).map_id (m,e.obj U ⊙ₗ n), Category.id_comp,
    Category.comp_id] at h
  exact h

end

omit [e.IsEquivalence] [e.Monoidal] [MonoidalCategory A] in
/-- A natural transformation of balanced bifunctors can be tested on
the essential image of the acting category. -/
theorem balanced_of_image [e.EssSurj] {F G : BalancedBifunctor B M N E}
    (a : F.toFunctor ⟶ G.toFunctor)
    (ha : ∀ m U n, (F.balance m (e.obj U) n).hom ≫ a.app (m,e.obj U ⊙ₗ n) =
      a.app (m ⊙ᵣ e.obj U,n) ≫ (G.balance m (e.obj U) n).hom) (m : M) (X : B) (n : N) :
    (F.balance m X n).hom ≫ a.app (m,X ⊙ₗ n) =
      a.app (m ⊙ᵣ X,n) ≫ (G.balance m X n).hom := by
  let i := e.objObjPreimageIso X
  apply (cancel_epi (F.toFunctor.map ((𝟙 m ⊙ᵣₘ i.hom) ×ₘ 𝟙 n))).mp
  rw [← Category.assoc, F.naturality, Category.assoc, a.naturality, ← Category.assoc, ha,
    Category.assoc, ← G.naturality, a.naturality_assoc]


variable (k : Type*) [Field k] [Abelian M] [Abelian N] [Abelian E]
    [Linear k M] [Linear k N] [Linear k E]

variable (M N E) in
/-- Restrict only the balancing data, preserving the functor and each component. -/
def balancedRestriction :
    letI := right e M
    letI := action e N
    RightExactBalancedFunctor B M N E k ⥤ RightExactBalancedFunctor A M N E k := by
  letI := right e M
  letI := action e N
  exact {
    obj T := ⟨T.obj.changeBase e,T.property⟩
    map a := ObjectProperty.homMk (show _ ⟶ _ from
      ⟨a.hom.hom,fun m U n => a.hom.comm m (e.obj U) n⟩) }

variable (M N E) in
theorem balancedRestriction_isEquivalence :
    letI := right e M
    letI := action e N
    (balancedRestriction e M N E k).IsEquivalence := by
  let := right e M
  let := action e N
  let L := balancedRestriction e M N E k
  let : L.Faithful := {
    map_injective := fun h => ObjectProperty.hom_ext _ (BalancedBifunctor.Hom.ext
      (congrArg (fun a => a.hom.hom) h)) }
  let : L.Full := {
    map_surjective := fun {F G} a =>
      ⟨ObjectProperty.homMk (show F.obj ⟶ G.obj from
        ⟨a.hom.hom, balanced_of_image e (F := F.obj) (G := G.obj) a.hom.hom a.hom.comm⟩), rfl⟩ }
  let : L.EssSurj := {
    mem_essImage F := by
      refine ⟨⟨extendPair e F.obj,F.property⟩,⟨ObjectProperty.isoMk _
        (BalancedBifunctor.isoMk (Iso.refl F.obj.toFunctor) ?_)⟩⟩
      intro m U n
      change (move e F.obj m (e.obj U) n).hom ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp, move_image]
      rfl }
  exact (show L.IsEquivalence from {})

universe v u
variable {k} {P : Type*} [Category* P] [Abelian P] [Linear k P]

/-- A relative Deligne product also represents balanced bifunctors
for the actions restricted along a tensor equivalence. -/
def relativeProduct
    (T : RelativeDeligneTensorProduct.{v,u} (C := B) (M := M) (N := N) (P := P) k) :
    letI := right e M
    letI := action e N
    RelativeDeligneTensorProduct.{v,u} (C := A) (M := M) (N := N) (P := P) k := by
  letI := right e M
  letI := action e N
  refine ⟨⟨T.tensor.obj.changeBase e,T.tensor.property⟩,?_⟩
  intro D _ _ _
  let := T.universal D
  let := balancedRestriction_isEquivalence e M N D k
  exact inferInstanceAs
    ((relativeDeligneRestriction D k T.tensor) ⋙ balancedRestriction e M N D k).IsEquivalence

end CatLib.RestrictAction
