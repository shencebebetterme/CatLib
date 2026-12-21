/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:24:45 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Translation
public import CatLib.TensorCategory.Module.Basic

/-! # Orbit sums of simple neutral submodules -/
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

def SimpleModule (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M] : Prop :=
  ∀ S : Topologizing M, S.Nontrivial → IsModuleSubcategory C S.obj → ∀ m, S.obj m

def components (γ : TensorGrading G C) (M : Type*) [Category* M] [Abelian M]
    [MonoidalLeftAction C M] := {P : Topologizing M // γ.Minimal P}

theorem separated (A : Set (Topologizing M)) (h : ∀ P ∈ A, γ.Minimal P) :
    Topologizing.Separated (fun i : A => i.val) := by
  intro i j ne X p q
  by_contra n
  exact ne (Subtype.ext ((h i.val i.property).eq (h j.val j.property) p q n))

theorem homogeneous [∀ m : M, (actionRight C m).Additive]
    (u : ∀ ⦃g X m⦄, γ.grade g X → P.obj m → P.obj (X ⊙ₗ m)) :
    IsModuleSubcategory C P.obj := by
  intro X m e
  let F := actionRight C m
  obtain ⟨n,A,t,a,r,i,p⟩ := γ.pieces X
  have w := congrArg (fun f => F.map f) p
  rw [F.map_sum,F.map_id] at w
  apply P.of_sum w
  intro j _
  exact ⟨_,u (a j) e,F.map (r j),F.map (i j),(F.map_comp _ _).symm⟩

namespace Strong
variable (s : γ.Strong) [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).PreservesMonomorphisms]
    [∀ X : C, (actionLeft M X).PreservesEpimorphisms]

def orbit (P : Topologizing M) (H : Subgroup G) : Set (Topologizing M) :=
  {Q | ∃ g ∈ H, s.translate g P = Q}

theorem orbit_minimal (t : γ.Minimal P) (H : Subgroup G) :
    ∀ Q ∈ s.orbit P H, γ.Minimal Q := by
  rintro _ ⟨g,_,rfl⟩
  exact s.minimal t g

def induced (t : γ.Minimal P) (H : Subgroup G) : Topologizing M :=
  Topologizing.join (fun i : s.orbit P H => i.val) (separated _ (s.orbit_minimal t H))

variable {H : Subgroup G}

theorem part (t : γ.Minimal P) (p : g ∈ H) :
    (s.translate g P).obj ≤ (s.induced t H).obj := by
  intro m h
  exact Topologizing.Span.single (P := fun i : s.orbit P H => i.val) ⟨_,g,p,rfl⟩ h

theorem contains (t : γ.Minimal P) (H : Subgroup G) : P.obj ≤ (s.induced t H).obj := by
  simpa only [s.one t.1] using s.part t H.one_mem

theorem graded
    (t : γ.Minimal P) (p : g ∈ H) (q : γ.grade g X) (v : (s.induced t H).obj m) :
    (s.induced t H).obj (X ⊙ₗ m) := by
  apply Topologizing.Span.map (P := fun i : s.orbit P H => i.val)
    (Q := fun i : s.orbit P H => i.val) (actionLeft M X) v
  rintro ⟨_,h,a,rfl⟩ n e
  exact s.part t (H.mul_mem p a) _ (s.action t.1 q e)

theorem irreducible (t : γ.Minimal P) (n : Q.Nontrivial)
    (u : ∀ ⦃g X m⦄, g ∈ H → γ.grade g X → Q.obj m → Q.obj (X ⊙ₗ m))
    (v : Q.obj ≤ (s.induced t H).obj) : Q = s.induced t H := by
  obtain ⟨m,p,z⟩ := n
  obtain ⟨⟨A,i,hi,rfl⟩,y,q,w,b⟩ := Topologizing.exists_overlap
    (P := fun j : s.orbit P H => j.val) Q (v _ p) p z
  have a := s.minimal t i
  have e : Q.inter (s.translate i P) = s.translate i P :=
    a.2.2 _ (fun _ _ f g => ⟨u H.one_mem f g.1,a.1 f g.2⟩) ⟨y,⟨q,w⟩,b⟩ (fun _ g => g.2)
  have k : (s.translate i P).obj ≤ Q.obj := by
    intro x h
    have : (Q.inter (s.translate i P)).obj x := by rw [e]; exact h
    exact this.1
  suffices r : (s.induced t H).obj ≤ Q.obj from Topologizing.ext fun x =>
    ⟨v x,r x⟩
  apply Topologizing.join_le
  rintro ⟨_,j,hj,rfl⟩
  change (s.translate j P).obj ≤ Q.obj
  have l : s.translate (j*i⁻¹) (s.translate i P) = s.translate j P := by
    rw [s.mul t.1,inv_mul_cancel_right]
  rw [← l]
  intro x h
  obtain ⟨X,f,m,g,⟨o⟩⟩ := s.recover h
  exact Q.obj.prop_of_iso o (u (H.mul_mem hj (H.inv_mem hi)) f (k _ g))

end Strong
end CatLib.TensorGrading
