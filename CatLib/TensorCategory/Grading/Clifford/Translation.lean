/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:23:46 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Strong

/-! # Translation of neutral submodules by homogeneous components -/
@[expose] public section
noncomputable section
namespace CatLib.TensorGrading
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {G C M : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]
  {γ : TensorGrading G C} {g h : G} {X Y : C} {m n : M}

variable {P Q : Topologizing M}

def Minimal (γ : TensorGrading G C) (P : Topologizing M) : Prop :=
  γ.Stable P ∧ P.Nontrivial ∧
    ∀ Q : Topologizing M, γ.Stable Q → Q.Nontrivial → Q.obj ≤ P.obj → Q = P

theorem Minimal.eq (a : γ.Minimal P) (b : γ.Minimal Q)
    (p : P.obj m) (q : Q.obj m) (n : ¬IsZero m) : P = Q := by
  let S := P.inter Q
  have u : γ.Stable S := fun _ _ t e => ⟨a.1 t e.1,b.1 t e.2⟩
  have v : S.Nontrivial := ⟨m,⟨p,q⟩,n⟩
  exact (a.2.2 S u v (fun _ e => e.1)).symm.trans (b.2.2 S u v (fun _ e => e.2))

namespace Strong
variable (s : γ.Strong) [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).PreservesMonomorphisms]
    [∀ X : C, (actionLeft M X).PreservesEpimorphisms]

theorem stable (t : γ.Stable P) (g : G) : γ.Stable (s.translate g P) := by
  intro X m p q
  apply (s.test t g).mpr
  intro Y u
  have w : γ.grade g⁻¹ (Y ⊗ X) := by simpa [TensorGrading.grade] using γ.tensor u p
  exact P.obj.prop_of_iso (αₗ Y X m) ((s.test t g).mp q w)

theorem moves (t : γ.Stable P) (p : γ.grade g X) (q : P.obj m) :
    (s.translate g P).obj (X ⊙ₗ m) := by
  apply (s.test t g).mpr
  intro Y u
  have w : γ.grade 1 (Y ⊗ X) := by simpa [TensorGrading.grade] using γ.tensor u p
  exact P.obj.prop_of_iso (αₗ Y X m) (t w q)

theorem recover (q : (s.translate g P).obj m) :
    ∃ X : C, γ.grade g X ∧ ∃ n, P.obj n ∧ Nonempty (X ⊙ₗ n ≅ m) := by
  exact ⟨_,s.first g,s.back g ⊙ₗ m,q,
    ⟨(αₗ _ _ m).symm ≪≫ (actionRight C m).mapIso (s.cancel g) ≪≫ λₗ[C] m⟩⟩

theorem image_iff (t : γ.Stable P) :
    (s.translate g P).obj m ↔
      ∃ X : C, γ.grade g X ∧ ∃ n, P.obj n ∧ Nonempty (X ⊙ₗ n ≅ m) := by
  refine ⟨s.recover,?_⟩
  rintro ⟨X,p,n,q,⟨e⟩⟩
  exact (s.translate g P).obj.prop_of_iso e (s.moves t p q)

theorem one (t : γ.Stable P) : s.translate 1 P = P := by
  ext m
  rw [s.image_iff t]
  constructor
  · rintro ⟨X,p,n,q,⟨e⟩⟩
    exact P.obj.prop_of_iso e (t p q)
  · exact fun h => ⟨_,γ.one,m,h,⟨λₗ[C] m⟩⟩

theorem action (t : γ.Stable P) (p : γ.grade g X) (q : (s.translate h P).obj m) :
    (s.translate (g*h) P).obj (X ⊙ₗ m) := by
  obtain ⟨Y,u,n,w,⟨e⟩⟩ := s.recover q
  exact (s.translate (g*h) P).obj.prop_of_iso (αₗ X Y n ≪≫ (actionLeft M X).mapIso e)
    (s.moves t (γ.tensor p u) w)

theorem mul (t : γ.Stable P) (g h : G) :
    s.translate g (s.translate h P) = s.translate (g*h) P := by
  ext m
  constructor
  · intro q
    obtain ⟨X,u,n,w,⟨e⟩⟩ := s.recover q
    exact (s.translate _ P).obj.prop_of_iso e (s.action t u w)
  · intro q
    apply (s.test (s.stable t h) g).mpr
    intro X u
    simpa using s.action t u q

theorem undo (t : γ.Stable P) (g : G) : s.translate g⁻¹ (s.translate g P) = P := by
  rw [s.mul t,inv_mul_cancel,s.one t]

theorem monotone (g : G) (e : P.obj ≤ Q.obj) : (s.translate g P).obj ≤ (s.translate g Q).obj :=
  fun _ q => e _ q

theorem nontrivial (t : γ.Stable P) (n : P.Nontrivial) (g : G) :
    (s.translate g P).Nontrivial := by
  obtain ⟨m,p,u⟩ := n
  have w : γ.grade g (s.back g⁻¹) := by simpa using s.second g⁻¹
  refine ⟨_,s.moves t w p,fun h => u ?_⟩
  let i : s.front g⁻¹ ⊙ₗ (s.back g⁻¹ ⊙ₗ m) ≅ m :=
    (αₗ _ _ m).symm ≪≫ (actionRight C m).mapIso (s.cancel g⁻¹) ≪≫ λₗ[C] m
  exact ((actionLeft M (s.front g⁻¹)).map_isZero h).of_iso i.symm

theorem minimal (t : γ.Minimal P) (g : G) : γ.Minimal (s.translate g P) := by
  refine ⟨s.stable t.1 _,s.nontrivial t.1 t.2.1 _,?_⟩
  intro Q u n e
  have w := s.monotone g⁻¹ e
  rw [s.undo t.1] at w
  have v := t.2.2 _ (s.stable u _) (s.nontrivial u n _) w
  rw [← v,s.mul u,mul_inv_cancel,s.one u]

end Strong
end CatLib.TensorGrading
