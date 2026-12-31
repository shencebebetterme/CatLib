/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:29:12 +08:00
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-! # Separating the graphs of a free finite action -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace FreeAction

variable {B G : Type} [CommRing B] [Group G] [MulSemiringAction G B]

def Free (G B : Type) [Group G] [CommRing B] [MulSemiringAction G B] : Prop :=
  ∀ (L : Type) [Field L] (ψ : B →+* L) (g : G), (∀ x, ψ (g • x) = ψ x) → g = 1

def SumOf (f : G → B) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a b : J → B), ∀ g, ∑ i, a i * (g • b i) = f g

namespace SumOf

variable {x y : G → B}

theorem unit : SumOf (1 : G → B) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,fun g => by simp⟩

theorem orbit (b : B) : SumOf (fun g : G => g • b) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => b,fun g => by simp⟩

theorem scale (b : B) (h : SumOf x) : SumOf (fun g => b*x g) := by
  obtain ⟨J,f,a,c,e⟩ := h
  exact ⟨J,f,fun i => b*a i,c,fun g => by dsimp only; rw [← e,Finset.mul_sum]; simp [mul_assoc]⟩

theorem add (h : SumOf x) (k : SumOf y) : SumOf (x+y) := by
  obtain ⟨I,u,a,b,e⟩ := h
  obtain ⟨J,v,c,d,f⟩ := k
  exact ⟨I ⊕ J,inferInstance,Sum.elim a c,Sum.elim b d,fun g => by
    simp [Fintype.sum_sum_type,e,f]⟩

theorem mul (h : SumOf x) (k : SumOf y) : SumOf (x*y) := by
  obtain ⟨I,u,a,b,e⟩ := h
  obtain ⟨J,v,c,d,f⟩ := k
  refine ⟨I × J,inferInstance,fun i => a i.1 * c i.2,fun i => b i.1 * d i.2,fun g => ?_⟩
  rw [Pi.mul_apply,← e,← f,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul']
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

end SumOf

def choices (B : Type) [CommRing B] [MulSemiringAction G B] (g : G) : Ideal B where
  carrier := {b | ∃ f : G → B, SumOf f ∧ f g = 0 ∧ f 1 = b}
  zero_mem' := ⟨_,SumOf.scale 0 (SumOf.unit (G := G)),by simp,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,h,u,rfl⟩ ⟨b,k,v,rfl⟩
    exact ⟨_,h.add k,by simp [u,v],rfl⟩
  smul_mem' := by
    rintro b _ ⟨a,h,u,rfl⟩
    exact ⟨_,SumOf.scale b h,by simp [u],rfl⟩

theorem difference (g : G) (b : B) : b - g • b ∈ choices B g := by
  refine ⟨_,(SumOf.orbit b).add (SumOf.scale (-(g • b)) SumOf.unit),?_,?_⟩
  · simp
  simp [sub_eq_add_neg]

theorem separate (free : Free G B) {g : G} (h : g ≠ 1) : (1:B) ∈ choices B g := by
  by_contra m
  obtain ⟨I,max,le⟩ := Ideal.exists_le_maximal (choices B g)
    (by intro e; apply m; rw [e]; exact Submodule.mem_top)
  apply h
  let _ : Field (B ⧸ I) := Ideal.Quotient.field I
  apply free (B ⧸ I) (Ideal.Quotient.mk I) g
  exact fun b => (Ideal.Quotient.eq.mpr (le (difference g b))).symm

theorem delta [Finite G] (free : Free G B) :
    ∃ (J : Type) (_ : Fintype J) (a b : J → B), ∀ g : G,
      ∑ i, a i * (g • b i) = if g = 1 then 1 else 0 := by
  let _ := Fintype.ofFinite G
  have aux (s : Finset G) : ∃ f : G → B, SumOf f ∧ f 1 = 1 ∧ ∀ g ∈ s, g ≠ 1 → f g = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,SumOf.unit,rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x,h,u,m⟩ := ih
      by_cases e : i = 1
      · subst i
        exact ⟨_,h,u,by simpa using m⟩
      obtain ⟨y,k,t,v⟩ := separate free e
      refine ⟨_,h.mul k,by simp [u,v],fun g hg ne => ?_⟩
      rcases Finset.mem_insert.mp hg with rfl|w
      · simp [t]
      simp [m g w ne]
  obtain ⟨f,⟨J,j,a,b,e⟩,one,off⟩ := aux Finset.univ
  refine ⟨J,j,a,b,fun g => ?_⟩
  rw [e]
  split
  · subst g; exact one
  exact off g (Finset.mem_univ g) ‹_›

end FreeAction

end CatLib.Frobenius.External.Companion.Specialization
