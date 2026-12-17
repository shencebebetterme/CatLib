/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Involution
public import CatLib.CategoryTheory.Linear.SchurIso
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Automatic coherence of a twisted involution

On a simple fixed by the underlying equivalence, the two comparisons
of the cube with the first power agree by Schur's lemma. The equation
propagates to every translate of that simple by the module lineator.
Epimorphic images and direct sums then give the equation everywhere.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Diagram.Involution

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

universe u

section Schur
variable {N : Type*} [Category* N] [Abelian N] [Linear ℂ N] [LocallyFinite ℂ N]
    (T : N ⥤ N) [T.IsEquivalence] [T.Linear ℂ] (a : T ⋙ T ≅ 𝟭 N)

/-- Coherence holds at a fixed simple by comparison with the square of
any isomorphism from the image to the fixed simple. -/
theorem simple (r : N) [Simple r] (e : T.obj r ≅ r) :
    a.hom.app (T.obj r) = T.map (a.hom.app r) := by
  let := simple_obj T r
  let := simple_obj T (T.obj r)
  obtain ⟨z,hz⟩ := exists_unit_smul_iso (split_of_isAlgClosed N ℂ (T.obj (T.obj r)))
    (a.app r) (T.mapIso e ≪≫ e)
  change a.hom.app r = (z : ℂ) • (T.map e.hom ≫ e.hom) at hz
  apply (cancel_mono e.hom).mp
  have h := a.hom.naturality e.hom
  change T.map (T.map e.hom) ≫ a.hom.app r = a.hom.app (T.obj r) ≫ e.hom at h
  rw [← h, hz, T.map_smul, T.map_comp, Linear.comp_smul, Linear.smul_comp, Category.assoc]

omit [T.IsEquivalence] [T.Linear ℂ] [LocallyFinite ℂ N] [Abelian N] [Linear ℂ N] in
private theorem transport {r m : N} (p : r ⟶ m)
    (e : a.hom.app (T.obj r) = T.map (a.hom.app r)) :
    T.map (T.map (T.map p)) ≫ a.hom.app (T.obj m) =
      T.map (T.map (T.map p)) ≫ T.map (a.hom.app m) := by
  have h := a.hom.naturality p
  change T.map (T.map p) ≫ a.hom.app m = a.hom.app r ≫ p at h
  have k := a.hom.naturality (T.map p)
  change T.map (T.map (T.map p)) ≫ a.hom.app (T.obj m) = a.hom.app (T.obj r) ≫ T.map p at k
  rw [k, e, ← T.map_comp, ← h, T.map_comp]

end Schur

section Translate
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C] {F : C ⥤ C} [F.Monoidal]
    (s : Involution F) {N : Type*} [Category* N] [MonoidalLeftAction C N]
    (T : N ⥤ N) (l : ∀ X : C, ∀ m : N, F.obj X ⊙ₗ T.obj m ≅ T.obj (X ⊙ₗ m))
    (a : T ⋙ T ≅ 𝟭 N)

private def q (s : Involution F) (T : N ⥤ N)
    (l : ∀ X : C, ∀ m : N, F.obj X ⊙ₗ T.obj m ≅ T.obj (X ⊙ₗ m)) (X : C) (m : N) :
    X ⊙ₗ T.obj (T.obj m) ≅ T.obj (T.obj (X ⊙ₗ m)) :=
  (actionRight C (T.obj (T.obj m))).mapIso (s.sq.app X) ≪≫
    l (F.obj X) (T.obj m) ≪≫ T.mapIso (l X m)

private theorem translate
    (left : ∀ {X Y : C} (f : X ⟶ Y) (m : N), F.map f ⊵ₗ T.obj m ≫ (l Y m).hom =
      (l X m).hom ≫ T.map (f ⊵ₗ m))
    (right : ∀ (X : C) {m n : N} (f : m ⟶ n), F.obj X ⊴ₗ T.map f ≫ (l X n).hom =
      (l X m).hom ≫ T.map (X ⊴ₗ f))
    (comm : ∀ X m, (q s T l X m).hom ≫ a.hom.app (X ⊙ₗ m) = X ⊴ₗ a.hom.app m)
    (X : C) (m : N) (e : a.hom.app (T.obj m) = T.map (a.hom.app m)) :
    a.hom.app (T.obj (X ⊙ₗ m)) = T.map (a.hom.app (X ⊙ₗ m)) := by
  have cross : (q s T l (F.obj X) (T.obj m)).hom ≫ T.map (T.map (l X m).hom) =
      (l X (T.obj (T.obj m))).hom ≫ T.map (q s T l X m).hom := by
    change (s.sq.hom.app (F.obj X) ⊵ₗ T.obj (T.obj (T.obj m)) ≫
      (l (F.obj (F.obj X)) (T.obj (T.obj m))).hom ≫ T.map (l (F.obj X) (T.obj m)).hom) ≫ _ =
      _ ≫ T.map (s.sq.hom.app X ⊵ₗ T.obj (T.obj m) ≫
        (l (F.obj X) (T.obj m)).hom ≫ T.map (l X m).hom)
    rw [← s.triple, ← Category.assoc (F.map _ ⊵ₗ _)]
    erw [left (s.sq.hom.app X) (T.obj (T.obj m)), T.map_comp, T.map_comp]
    simp only [Category.assoc, Functor.id_obj]
  have nat := a.hom.naturality (l X m).hom
  change T.map (T.map (l X m).hom) ≫ a.hom.app (T.obj (X ⊙ₗ m)) =
    a.hom.app (F.obj X ⊙ₗ T.obj m) ≫ (l X m).hom at nat
  apply (cancel_epi ((q s T l (F.obj X) (T.obj m)).hom ≫ T.map (T.map (l X m).hom))).mp
  rw [Category.assoc, nat, ← Category.assoc, comm, e, cross]
  rw [Category.assoc (l _ _).hom, ← T.map_comp, comm]
  exact right X (a.hom.app m)

end Translate

variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    {F : C ⥤ C} [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]
    {M : SemisimpleModuleModel.{u} ℂ C}

/-- Coherent descent datum for any rank-two twisted equivalence. -/
theorem coherent (s : Involution F) (H : HeckeRules C) (swap : H.Reverses F)
    (hm : H.Lifts M .r2) (U : ModuleEquivalence C M.carrier (M.restrict F).carrier)
    (b : (s.square U).toModuleFunctor ≅ ModuleFunctor.id C M.carrier) (m : M.carrier) :
    b.hom.hom.app (U.toFunctor.obj m) = U.toFunctor.map (b.hom.hom.app m) := by
  let T : M.carrier ⥤ M.carrier := U.toFunctor
  let : T.IsEquivalence := U.isEquivalence
  let : T.Linear ℂ := ModuleFunctor.linearOfAction ℂ U.toModuleFunctor
  let : T.Additive := Functor.additive_of_preserves_binary_products _
  let a : T ⋙ T ≅ 𝟭 M.carrier := ModuleFunctor.forget.mapIso b
  let l (X : C) (n : M.carrier) : F.obj X ⊙ₗ T.obj n ≅ T.obj (X ⊙ₗ n) :=
    μₗIso U.toFunctor X n
  have comm (X n) : (q s T l X n).hom ≫ a.hom.app (X ⊙ₗ n) = X ⊴ₗ a.hom.app n :=
    (b.hom.comm X n).trans (Category.comp_id _)
  obtain ⟨i, ⟨e⟩⟩ := fixed H swap hm U
  have base := simple T a i.rep e
  have each (j : SimpleClass M.carrier) : a.hom.app (T.obj j.rep) = T.map (a.hom.app j.rep) := by
    obtain ⟨X,p,hp⟩ := M.indecomposable.exists_translate_epi M.semisimple i j
    apply (cancel_epi (T.map (T.map (T.map p)))).mp
    exact transport T a p (translate s T l a
      (fun f n => μₗ_naturality_left U.toFunctor f n)
      (fun Y {_ _} g => μₗ_naturality_right U.toFunctor Y g) comm X _ base)
  change a.hom.app (T.obj m) = T.map (a.hom.app m)
  exact Semisimple.map_ext_simple (T ⋙ T ⋙ T) (M.semisimple m)
    (fun j p => transport T a p (each j))

end CatLib.MoritaClassification.Diagram.Involution
