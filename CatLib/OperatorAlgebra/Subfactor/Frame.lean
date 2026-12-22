/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:54:32 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Basis
public import CatLib.CategoryTheory.Linear.EilenbergWatts.Equivalence

/-! # Traces on finite projective modules from a resolution of the identity -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat

variable {N : Type} [Ring N]

/-- A frame on a left module, expressed by module maps. -/
structure Frame (X : ModuleCat.{0} N) where
  size : ℕ
  p : Fin size → (X ⟶ regular N)
  q : Fin size → (regular N ⟶ X)
  total : ∑ i, p i ≫ q i = 𝟙 X

namespace Frame
variable {X Y : ModuleCat.{0} N}

def unit (N : Type) [Ring N] : Frame (regular N) where
  size := 1
  p _ := 𝟙 _
  q _ := 𝟙 _
  total := by simp

variable {M : Type} [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M] (P : Inclusion N M)

def value (f : regular N ⟶ regular N) : ℂ := P.tr (f.hom 1)

theorem value_sum {I : Type} [Fintype I] (f : I → (regular N ⟶ regular N)) :
    value P (∑ i, f i) = ∑ i, value P (f i) := by
  simp [value]

theorem value_comp (f g : regular N ⟶ regular N) :
    value P (f ≫ g) = value P (g ≫ f) := by
  obtain ⟨a,rfl⟩ := (elementEquiv _).surjective f
  obtain ⟨b,rfl⟩ := (elementEquiv _).surjective g
  change P.tr (1 * a * b) = P.tr (1 * b * a)
  rw [one_mul,one_mul,P.trace_mul]

def trace (D : Frame X) (f : X ⟶ X) : ℂ := ∑ i, value P (D.q i ≫ f ≫ D.p i)

def dim (D : Frame X) := (trace P D (𝟙 X)).re

theorem trace_sum (D : Frame X) {I : Type} [Fintype I] (f : I → (X ⟶ X)) :
    trace P D (∑ i, f i) = ∑ i, trace P D (f i) := by
  simp only [trace,Preadditive.sum_comp,Preadditive.comp_sum,value_sum]
  exact Finset.sum_comm

theorem cyclic (D : Frame X) (E : Frame Y) (f : X ⟶ Y) (g : Y ⟶ X) :
    trace P D (f ≫ g) = trace P E (g ≫ f) := by
  calc
    _ = trace P D (f ≫ (∑ j, E.p j ≫ E.q j) ≫ g) := by rw [E.total,Category.id_comp]
    _ = ∑ i, ∑ j, value P ((D.q i ≫ f ≫ E.p j) ≫ (E.q j ≫ g ≫ D.p i)) := by
      simp only [trace,Preadditive.sum_comp,Preadditive.comp_sum,value_sum,Category.assoc]
    _ = ∑ j, ∑ i, value P ((E.q j ≫ g ≫ D.p i) ≫ (D.q i ≫ f ≫ E.p j)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => value_comp _ _ _
    _ = trace P E (g ≫ (∑ i, D.p i ≫ D.q i) ≫ f) := by
      simp only [trace,Preadditive.sum_comp,Preadditive.comp_sum,value_sum,Category.assoc]
    _ = _ := by rw [D.total,Category.id_comp]

theorem dim_eq (D : Frame X) (E : Frame Y) (e : X ≅ Y) : dim P D = dim P E := by
  simpa [dim] using congrArg Complex.re (cyclic P D E e.hom e.inv)

theorem unit_dim : dim P (unit N) = 1 := by
  simp [dim,trace,unit,value,P.normalized]

/-- A frame for which the Gram idempotent is self-adjoint. -/
def Orthogonal (D : Frame X) : Prop :=
  ∀ i j, star ((D.q i ≫ D.p j).hom 1) = (D.q j ≫ D.p i).hom 1

theorem value_mul (f g : regular N ⟶ regular N) :
    value P (f ≫ g) = P.tr (f.hom 1 * g.hom 1) := by
  obtain ⟨b,rfl⟩ := (elementEquiv _).surjective g
  change P.tr (f.hom 1 * b) = P.tr (f.hom 1 * (1 * b))
  rw [one_mul]

theorem Orthogonal.positive (D : Frame X) (h : D.Orthogonal) (nz : 𝟙 X ≠ 0) :
    0 < dim P D := by
  let a (i j : Fin D.size) := (D.q i ≫ D.p j).hom 1
  have e : dim P D = ∑ i, ∑ j, (P.tr (a i j * star (a i j))).re := by
    unfold dim trace
    rw [← D.total]
    simp only [Preadditive.sum_comp,Preadditive.comp_sum,value_sum,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [Category.assoc,← Category.assoc (D.q i),value_mul]
      unfold a
      rw [h]
  rw [e]
  by_contra! le
  have z (i j : Fin D.size) : a i j = 0 := by
    apply P.faithful
    refine le_antisymm (le_trans ?_ le) (P.positive _)
    exact le_trans (Finset.single_le_sum (f:=fun t => (P.tr (a i t * star (a i t))).re)
      (fun _ _ => P.positive _) (Finset.mem_univ j))
      (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => P.positive _)
        (Finset.mem_univ i))
  have vanish (i j : Fin D.size) : D.q i ≫ D.p j = 0 :=
    ModuleCat.hom_ext (LinearMap.ext_ring (z i j))
  have q (i : Fin D.size) : D.q i = 0 := by
    rw [← Category.comp_id (D.q i),← D.total,Preadditive.comp_sum]
    simp [← Category.assoc,vanish]
  exact nz (by rw [← D.total]; simp [q])

end Frame

end CatLib.Subfactor
