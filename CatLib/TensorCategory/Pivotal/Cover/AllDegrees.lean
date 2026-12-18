/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:25:36 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Naturality

/-! # Indicators in all integer degrees -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

/-- The closure using the chosen map to the double dual. Shimizu calls
this the right dimension, with the inverse lift giving the left one. -/
def closure (V : PivotalPair C) : 𝟙_ C ⟶ 𝟙_ C := (leftQuantumTrace V.lift.hom).asHom

theorem closure_iso {V W : PivotalPair C} (e : V ≅ W) : closure V = closure W := by
  let i : V.obj ≅ W.obj := (forget C).mapIso e
  have h : i.hom ≫ W.lift.hom = V.lift.hom ≫ (doubleDual C).map i.hom := e.hom.2
  have t : V.lift.hom = i.hom ≫ i.inv ≫ V.lift.hom := by simp
  unfold closure
  rw [t, leftQuantumTrace_cyclic, assoc, ← h, Iso.inv_hom_id_assoc]

theorem closure_dual (V : PivotalPair C) :
    closure (dual V) = (η_ (V.objᘁ : C) ((V.objᘁ : C)ᘁ) ≫
      (V.objᘁ : C) ◁ V.lift.inv) ≫ ε_ V.obj (V.objᘁ) := by
  change η_ (V.objᘁ : C) ((V.objᘁ : C)ᘁ) ≫
    V.lift.invᘁ ▷ (doubleDual C).obj V.obj ≫ ε_ ((doubleDual C).obj V.obj) (((doubleDual C).obj V.obj)ᘁ) = _
  rw [rightAdjointMate_comp_evaluation,assoc]

theorem closure_pairings {X : C} (P : Pairings X) :
    closure ⟨X,P.liftIso⟩ = P.forward.coevaluation' ≫ P.backward.evaluation' := by
  have h := leftQuantumTrace_of_pairings P.forward P.backward (𝟙 X)
  dsimp only at h
  rw [id_comp,id_whiskerRight,id_comp] at h
  exact h

theorem closure_map (F : C ⥤ D) [F.Monoidal] (V : PivotalPair C) :
    closure (image F V) = ε F ≫ F.map (closure V) ≫ η F := by
  let P := Pairings.ofLift V.lift
  have he : V = (⟨V.obj, P.liftIso⟩ : PivotalPair C) := by
    simp [P, Pairings.liftIso_ofLift]
  suffices ∀ X (Q : Pairings X), closure (image F ⟨X,Q.liftIso⟩) =
      ε F ≫ F.map (closure ⟨X,Q.liftIso⟩) ≫ η F by
    exact he.symm ▸ this V.obj P
  intro X Q
  have i : image F ⟨X,Q.liftIso⟩ = (⟨F.obj X, (push F Q).liftIso⟩ : PivotalPair D) :=
    congrArg (fun b => (⟨F.obj X,b⟩ : PivotalPair D)) (Iso.ext (image_pairings F Q))
  rw [i,closure_pairings,closure_pairings]
  change (ε F ≫ F.map Q.forward.coevaluation' ≫ δ F X Q.dual) ≫ μ F X Q.dual ≫
    F.map Q.backward.evaluation' ≫ η F = _
  simp only [assoc,δ_μ_assoc,F.map_comp]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Degree zero with a nonnegative exponent uses the dimension as an
endomorphism of the unit. No simplicity of the unit is required. -/
def empty (V : PivotalPair C) (r : ℕ) : k :=
  LinearMap.trace k _ ((Linear.rightComp k (𝟙_ C) (closure V)) ^ r)

/-- Definition 5.1. Degree zero winds by the left dimension for nonnegative
winding. Negative degrees use the dual pivotal object. -/
def indicator (V : PivotalPair C) : ℤ → ℤ → k
  | .ofNat (n+1), r => positive k V n r
  | .negSucc n, r => positive k (dual V) n (-r)
  | .ofNat 0, .ofNat r => empty k (dual V) r
  | .ofNat 0, .negSucc r => empty k V (r+1)

/-- Formula (5.1), including both signs of winding on the empty word. -/
theorem indicator_dual (V : PivotalPair C) (n r : ℤ) :
    indicator k V n r = indicator k (dual V) (-n) (-r) := by
  let i : V ≅ dual (dual V) := bidual V
  match n,r with
  | .ofNat (n+1), r =>
    change positive k V n r = positive k (dual (dual V)) n (- -r)
    rw [neg_neg,positive_iso k i]
  | .negSucc n, r => rfl
  | .ofNat 0, .ofNat 0 => simp [indicator,empty]
  | .ofNat 0, .ofNat (r+1) => rfl
  | .ofNat 0, .negSucc r =>
    change empty k V (r+1) = empty k (dual (dual V)) (r+1)
    unfold empty
    rw [closure_iso i]

variable [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem empty_map (V : PivotalPair C) (r : ℕ) :
    empty k V r = empty k (image F V) r := by
  let e : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[k] (𝟙_ D ⟶ 𝟙_ D) := wordEquiv k F (𝟙_ C) 0
  let u := Linear.rightComp k (𝟙_ C) (closure V)
  let v := Linear.rightComp k (𝟙_ D) (closure (image F V))
  have h : e.conjRingEquiv u = v := by
    ext f
    obtain ⟨g,rfl⟩ := e.surjective f
    change e (u (e.symm (e g))) = v (e g)
    rw [e.symm_apply_apply]
    have a (f : 𝟙_ C ⟶ 𝟙_ C) : e f = ε F ≫ F.map f ≫ η F := wordEquiv_apply k F (𝟙_ C) 0 f
    rw [a,a]
    change ε F ≫ F.map (g ≫ closure V) ≫ η F =
      (ε F ≫ F.map g ≫ η F) ≫ closure (image F V)
    rw [closure_map,F.map_comp,assoc,assoc,assoc,η_ε_assoc]
  change LinearMap.trace k _ (u ^ r) = LinearMap.trace k _ (v ^ r)
  rw [← h,← map_pow]
  exact (LinearMap.trace_conj' (u ^ r) e).symm

/-- Shimizu, Theorem 5.3. -/
theorem indicator_map (V : PivotalPair C) (n r : ℤ) :
    indicator k V n r = indicator k (image F V) n r := by
  let i : dual (image F V) ≅ image F (dual V) := dualComparison (map F) V
  match n,r with
  | .ofNat (n+1), r => exact positive_map k F V n r
  | .negSucc n, r => exact (positive_map k F (dual V) n (-r)).trans (positive_iso k i.symm n (-r))
  | .ofNat 0, .ofNat r =>
    refine (empty_map k F (dual V) r).trans ?_
    change empty k _ _ = empty k (dual (image F V)) r
    unfold empty
    rw [closure_iso i]
  | .ofNat 0, .negSucc r => exact empty_map k F V (r+1)


end CatLib.FusionCenter.PivotalPair
