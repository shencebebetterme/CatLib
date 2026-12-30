/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:23:46 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.BraidingMatrix

/-! # Natural crossings as matrices on multiplicity spaces

A crossing can be specified before choosing an associator. Restriction to
each pair of lines gives a matrix, and naturality recovers its action on
all homogeneous vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory FusionChannels
set_option backward.isDefEq.respectTransparency false
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}

/-- The matrix from the fusion space of `a,b` to the fusion space of `b,a`,
with source slots indexing the rows. -/
abbrev CrossingMatrix (N : Rules I M) (k : Type z) :=
  ∀ a b c : I, Matrix (N.Slot a b c) (N.Slot b a c) k

namespace CrossingMatrix
variable (R S : N.CrossingMatrix k)
local notation "L" => GradedVec.line k

/-- Apply a matrix of crossings on every graded summand. -/
def map (X Y : GradedVec k I) : N.tensor X Y ⟶ N.tensor Y X :=
  hom fun c => N.desc X Y c fun a b i =>
    if h : N.allows a b c i then
      ∑ j : N.Slot b a c, R a b c ⟨i,h⟩ j • (N.pure Y X b a c j).flip
    else 0

theorem map_pure (X Y : GradedVec k I) (a b c : I) (i : N.Slot a b c)
    (x : Fiber X a) (y : Fiber Y b) :
    component (map R X Y) c (N.pure X Y a b c i x y) =
      ∑ j : N.Slot b a c, R a b c i j • N.pure Y X b a c j y x := by
  simp [map, i.property, LinearMap.sum_apply]

theorem naturality {X X' Y Y' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y') :
    N.tensorHom f g ≫ map R X' Y' = map R X Y ≫ N.tensorHom g f := by
  apply hom_ext
  intro c
  apply N.tensor_ext
  intro a b i hi x y
  simp only [component_comp,tensorHom_pure,map_pure R _ _ _ _ _ ⟨i,hi⟩,map_sum,map_smul]

theorem vertex (a b c : I) (i : N.Slot a b c) :
    N.slotVertex k a b c i ≫ map R (L a) (L b) =
      ∑ j : N.Slot b a c, R a b c i j • N.slotVertex k b a c j := by
  apply (homFromLine c _).injective
  rw [map_sum]
  simp only [map_smul]
  have app {X : GradedVec k I} (f : L c ⟶ X) :
      homFromLine c X f = component f c (lineOne c) := rfl
  simp only [app,component_comp,slotVertex_generator,map_pure]

/-- Read the matrix on homogeneous lines in the canonical trivalent bases. -/
def read (t : ∀ X Y : GradedVec k I, N.tensor X Y ⟶ N.tensor Y X) : N.CrossingMatrix k :=
  fun a b c i j => (N.slotBasis k b a c).repr (N.slotVertex k a b c i ≫ t (L a) (L b)) j

theorem read_vertex (t : ∀ X Y : GradedVec k I, N.tensor X Y ⟶ N.tensor Y X)
    (a b c : I) (i : N.Slot a b c) :
    N.slotVertex k a b c i ≫ t (L a) (L b) =
      ∑ j : N.Slot b a c, read t a b c i j • N.slotVertex k b a c j := by
  simpa only [read,slotBasis_apply] using ((N.slotBasis k b a c).sum_repr
    (N.slotVertex k a b c i ≫ t (L a) (L b))).symm

theorem map_read (t : ∀ X Y : GradedVec k I, N.tensor X Y ⟶ N.tensor Y X)
    (nat : ∀ {X X' Y Y'} (f : X ⟶ X') (g : Y ⟶ Y'),
      N.tensorHom f g ≫ t X' Y' = t X Y ≫ N.tensorHom g f) :
    map (read t) = t := by
  funext X Y
  apply hom_ext
  intro c
  apply N.tensor_ext
  intro a b i hi x y
  let f := (homFromLine a X).symm x
  let g := (homFromLine b Y).symm y
  have h := (vertex (read t) a b c ⟨i,hi⟩).trans (read_vertex t a b c ⟨i,hi⟩).symm
  have eq := congrArg (fun v => N.slotVertex k a b c i ≫ v)
    (naturality (read t) f g)
  rw [← Category.assoc, ← Category.assoc, h] at eq
  simp only [Category.assoc, ← nat] at eq
  have v := congrArg (fun w => component w c (lineOne c)) eq
  simpa only [component_comp,slotVertex_generator,tensorHom_pure,f,g,line_map] using v

/-- Equality can be tested on any outgoing trivalent basis, including
the empty basis. -/
theorem coefficients_eq {a b c : I} {u v : N.Slot a b c → k}
    (h : ∑ i, u i • N.slotVertex k a b c i = ∑ i, v i • N.slotVertex k a b c i) :
    u = v := by
  funext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (N.slot_independent k a b c)
    (fun j => u j - v j) (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]) i)

@[simp] theorem read_map : read (map R) = R := by
  funext a b c
  ext i j
  exact congrFun (coefficients_eq ((read_vertex (map R) a b c i).symm.trans
    (vertex R a b c i))) j

theorem vertex_comp (a b c : I) (i : N.Slot a b c) :
    N.slotVertex k a b c i ≫ map R (L a) (L b) ≫ map S (L b) (L a) =
      ∑ j : N.Slot a b c, (R a b c * S b a c) i j • N.slotVertex k a b c j := by
  rw [← Category.assoc,vertex]
  simp only [Preadditive.sum_comp,Linear.smul_comp,vertex,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,Matrix.mul_apply]

theorem map_comp_iff :
    (∀ X Y, map R X Y ≫ map S Y X = 𝟙 _) ↔ ∀ a b c, R a b c * S b a c = 1 := by
  constructor
  · intro h a b c
    ext i j
    have eq := vertex_comp R S a b c i
    rw [h,Category.comp_id] at eq
    have e : N.slotVertex k a b c i =
        ∑ j : N.Slot a b c, (1 : Matrix _ _ k) i j • N.slotVertex k a b c j := by
      simp [Matrix.one_apply,ite_smul]
    exact congrFun (coefficients_eq (eq.symm.trans e)) j
  · intro h X Y
    apply hom_ext
    intro c
    apply N.tensor_ext
    intro a b i hi x y
    rw [component_comp,map_pure R X Y a b c ⟨i,hi⟩]
    simp only [map_sum,map_smul,map_pure,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, h]
    simp [Matrix.one_apply, ite_smul]

end CrossingMatrix
end CatLib.FusionMultiplicity.Rules
