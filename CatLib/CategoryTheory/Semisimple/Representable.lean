/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Linear.Yoneda
public import CatLib.CategoryTheory.Semisimple.SimpleRepresentatives
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section
/-!
# Finite-dimensional presheaves on finite semisimple categories are representable

Let `C` be a finite semisimple category over an algebraically closed field.  A linear presheaf on
`C` with finite-dimensional values is represented by the sum of the simple objects, each as often
as the dimension of the value there.

* `exists_representing`: a representing object with its universal element.
-/

universe w v u w'

open CatLib CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Linear.IsFiniteSemisimple

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

variable (V : C → Type w') [∀ X, AddCommGroup (V X)] [∀ X, Module k (V X)]

/-- A universal element is detected on simple representatives. -/
theorem bijective_of_representatives [HasSimpleBiproducts C]
    (act : ∀ {X Y : C}, (X ⟶ Y) →ₗ[k] V Y →ₗ[k] V X)
    (act_id : ∀ (X : C) (a : V X), act (𝟙 X) a = a)
    (act_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (a : V Z), act (f ≫ g) a = act f (act g a))
    {J : C} (u : V J)
    (hS : ∀ S : SimpleClass C, Function.Bijective fun f : S.rep ⟶ J => act f u) (X : C) :
    Function.Bijective fun f : X ⟶ J => act f u := by
  obtain ⟨D⟩ := SimpleClass.nonempty_decomposition X
  refine ⟨fun f g hfg => ?_, fun a => ?_⟩
  · have hj (j : Fin D.n) : D.ι j ≫ f = D.ι j ≫ g := by
      refine (hS (D.idx j)).1 ?_
      change act _ u = act _ u
      rw [act_comp _ f, act_comp _ g]
      exact congrArg (act (D.ι j)) hfg
    exact (D.total_comp f).symm.trans ((Finset.sum_congr rfl fun j _ =>
      congrArg (D.π j ≫ ·) (hj j)).trans (D.total_comp g))
  · choose f hf using fun j => (hS (D.idx j)).2 (act (D.ι j) a)
    change ∀ j, act (f j) u = act (D.ι j) a at hf
    refine ⟨∑ j, D.π j ≫ f j, ?_⟩
    change act _ u = a
    calc act (∑ j, D.π j ≫ f j) u = act (∑ j, D.π j ≫ D.ι j) a := by
          rw [map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
          exact Finset.sum_congr rfl fun j _ => by rw [act_comp, hf, act_comp]
      _ = a := by rw [D.total, act_id]

variable [∀ X, FiniteDimensional k (V X)]

/-- **A linear presheaf with finite-dimensional values on a finite semisimple category over an
algebraically closed field is representable.** -/
theorem exists_representing [IsAlgClosed k] (h : Linear.IsFiniteSemisimple k C)
    (act : ∀ {X Y : C}, (X ⟶ Y) →ₗ[k] V Y →ₗ[k] V X)
    (act_id : ∀ (X : C) (a : V X), act (𝟙 X) a = a)
    (act_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (a : V Z), act (f ≫ g) a = act f (act g a)) :
    ∃ (J : C) (u : V J), ∀ X : C, Function.Bijective fun f : X ⟶ J => act f u := by
  classical
  have := h.toIsSemisimpleCategory
  have := h.finite_simpleClasses
  let : Fintype (SimpleClass C) := Fintype.ofFinite _
  let ι := Σ S : SimpleClass C, Fin (Module.finrank k (V S.rep))
  let F : ι → C := fun i => i.1.rep
  let b (S : SimpleClass C) := Module.finBasis k (V S.rep)
  let J : C := ⨁ F
  obtain ⟨u, hu⟩ : ∃ u : V J, ∀ i : ι, act (biproduct.ι F i) u = b i.1 i.2 := by
    refine ⟨∑ i : ι, act (biproduct.π F i) (b i.1 i.2), fun i => ?_⟩
    simp only [map_sum, ← act_comp]
    rw [Finset.sum_eq_single i]
    · rw [biproduct.ι_π_self, act_id]
    · intro j _ hj
      rw [biproduct.ι_π_ne F hj.symm, map_zero, LinearMap.zero_apply]
    · simp
  -- the case of a member of the family
  have hS (S : SimpleClass C) : Function.Bijective fun f : S.rep ⟶ J => act f u := by
    have hzero (T : SimpleClass C) (hT : T ≠ S) (f : S.rep ⟶ T.rep) : f = 0 := by
      by_contra hf
      have := h.isIso_of_ne_zero inferInstance inferInstance hf
      exact hT (SimpleClass.eq_of_iso (asIso f).symm)
    have hend (f : S.rep ⟶ S.rep) : ∃ c : k, f = c • 𝟙 S.rep :=
      h.end_eq_smul_id f
    have hdec (f : S.rep ⟶ J) : ∃ c : Fin (Module.finrank k (V S.rep)) → k,
        f = ∑ j, c j • biproduct.ι F ⟨S, j⟩ := by
      choose c hc using fun j => hend (f ≫ biproduct.π F ⟨S, j⟩)
      refine ⟨c, biproduct.hom_ext _ _ fun i => ?_⟩
      obtain ⟨T, j⟩ := i
      by_cases hT : T = S
      · subst hT
        rw [hc j, Preadditive.sum_comp, Finset.sum_eq_single j]
        · rw [Linear.smul_comp, biproduct.ι_π_self]
        · intro l _ hl
          rw [Linear.smul_comp, biproduct.ι_π_ne F (fun h' => hl ?_), smul_zero]
          simpa [ι] using h'
        · simp
      · exact (hzero T hT _).trans (hzero T hT _).symm
    have hact (c : Fin (Module.finrank k (V S.rep)) → k) :
        act (∑ j, c j • biproduct.ι F ⟨S, j⟩) u = ∑ j, c j • b S j := by
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, LinearMap.smul_apply]
        exact congrArg (c j • ·) (hu ⟨S, j⟩)
    refine ⟨fun f g hfg => ?_, fun a => ?_⟩
    · obtain ⟨c, rfl⟩ := hdec f
      obtain ⟨d, rfl⟩ := hdec g
      have hcd : ∑ j, c j • b S j = ∑ j, d j • b S j := (hact c).symm.trans (hfg.trans (hact d))
      have hcd' := congrArg (b S).equivFun hcd
      rw [← (b S).equivFun_symm_apply, ← (b S).equivFun_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hcd'
      rw [hcd']
    · exact ⟨∑ j, (b S).repr a j • biproduct.ι F ⟨S, j⟩, (hact _).trans ((b S).sum_repr a)⟩
  exact ⟨J, u, bijective_of_representatives V act act_id act_comp u hS⟩

/-- A universal element for a linear presheaf with finite-dimensional values.
The value universe can differ from both universes of the source category. -/
theorem exists_representing_presheaf [IsAlgClosed k] (h : Linear.IsFiniteSemisimple k C)
    (P : Cᵒᵖ ⥤ ModuleCat.{w'} k) [P.Additive] [P.Linear k]
    [∀ X : Cᵒᵖ, Module.Finite k (P.obj X)] :
    ∃ (J : C) (u : P.obj (op J)), ∀ X : C, Function.Bijective fun f : X ⟶ J => P.map f.op u := by
  let act {X Y : C} : (X ⟶ Y) →ₗ[k] P.obj (op Y) →ₗ[k] P.obj (op X) :=
    { toFun := fun f => (P.map f.op).hom
      map_add' := fun f g => by rw [op_add, P.map_add]; rfl
      map_smul' := fun r f => by rw [op_smul, P.map_smul]; rfl }
  refine h.exists_representing (fun X => P.obj (op X)) act ?_ ?_
  · intro X a
    change P.map (𝟙 X).op a = a
    rw [op_id, P.map_id]
    rfl
  · intro X Y Z f g a
    change P.map (f ≫ g).op a = P.map f.op (P.map g.op a)
    rw [op_comp, P.map_comp]
    rfl

/-- A linear functor out of a finite semisimple category admits universal arrows
to every object with finite-dimensional incoming Hom spaces. -/
theorem exists_universalArrow [IsAlgClosed k] (h : Linear.IsFiniteSemisimple k C)
    {M : Type*} [Category* M] [Preadditive M] [Linear k M] (F : C ⥤ M) [F.Additive] [F.Linear k]
    (n : M) [∀ X : C, Module.Finite k (F.obj X ⟶ n)] :
    ∃ (J : C) (ε : F.obj J ⟶ n), ∀ X : C, Function.Bijective fun f : X ⟶ J => F.map f ≫ ε := by
  let P := F.op ⋙ (linearYoneda k M).obj n
  have : F.op.Linear k := ⟨fun f r => Quiver.Hom.unop_inj (F.map_smul r f.unop)⟩
  have : ∀ X : Cᵒᵖ, Module.Finite k (P.obj X) :=
    fun X => inferInstanceAs (Module.Finite k (F.obj X.unop ⟶ n))
  exact h.exists_representing_presheaf P

end CategoryTheory.Linear.IsFiniteSemisimple
