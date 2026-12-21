/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:06:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.LoewyFiltration
public import CatLib.CategoryTheory.Abelian.CoverExtension
public import CatLib.CategoryTheory.Abelian.ProjectiveCoverSums

/-! # The radical of a projective cover and compositions between covers -/

@[expose] public section
noncomputable section
namespace CatLib.Loewy
open CategoryTheory Limits Category ActionEnd
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]

local notation "B" => SimpleProjectiveCovers.choose k M
local notation "P" => SimpleProjectiveCovers.obj B
local notation "p" => SimpleProjectiveCovers.π B
local notation "R" => rad k M

abbrev cap (n : ℕ) := (tau k (stage k (M := M) n)).obj

def proj (n : ℕ) (X : M) : X ⟶ (cap k n).obj X := (quotient k (stage k n)).hom.app X
instance (n : ℕ) (X : M) : Epi (proj k n X) := quotient_app_epi k _ X

@[reassoc] theorem proj_natural (n : ℕ) {X Y : M} (f : X ⟶ Y) :
    f ≫ proj k n Y = proj k n X ≫ (cap k n).map f :=
  (quotient k (stage k n)).hom.naturality f

theorem proj_kernel (n : ℕ) {X Y : M} (f : Y ⟶ X) :
    f ≫ proj k n X = 0 ↔ ∃ b, b ≫ inclusion k n X = f := by
  have h : Subobject.mk (kernel.ι (proj k n X)) ≤ Subobject.mk (inclusion k n X) :=
    (kernel_cap k n X).ge
  constructor
  · intro e
    exact ⟨kernel.lift _ f e ≫ Subobject.ofMkLEMk _ _ h,by
      rw [assoc,Subobject.ofMkLEMk_comp,kernel.lift_ι]⟩
  rintro ⟨b,rfl⟩
  rw [assoc,(quotient_iff k n (proj k n X)).mp (tau_mem k _ X),comp_zero]

theorem cover_radical (j : SimpleClass M) {X : M} (a : X ⟶ P j) :
    a ≫ p j = 0 ↔ ∃ b, b ≫ inc k (P j) = a := by
  rw [factors_iff]
  refine ⟨fun h L _ f => ?_,fun h => h _ (p j)⟩
  obtain ⟨g,rfl⟩ := ((B).isCover j).factors_to_simple k f
  rw [← assoc,h,zero_comp]

theorem off_diagonal [IsAlgClosed k] {i j : SimpleClass M} (ne : i ≠ j) (f : P i ⟶ P j) :
    ∃ b, b ≫ inc k (P j) = f := by
  apply (cover_radical k j f).mp
  have dim := (B).finrank_hom_rep k (split_of_isAlgClosed M k) i j
  rw [ite_eq_right ne] at dim
  let := Module.finrank_zero_iff.mp dim
  exact Subsingleton.elim _ _

theorem π_ne (i : SimpleClass M) : p i ≠ 0 :=
  by
    let := ((B).isCover i).epi
    exact fun h => Simple.not_isZero i.rep (IsZero.of_epi_eq_zero (p i) h)

theorem decompose [IsAlgClosed k] {i : SimpleClass M} (f : P i ⟶ P i) :
    ∃ (a : k) (b : P i ⟶ (R).obj (P i)), a • 𝟙 _ + b ≫ inc k (P i) = f := by
  have dim := (B).finrank_hom_rep k (split_of_isAlgClosed M k) i i
  rw [ite_eq_left rfl] at dim
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' _ (π_ne k i)).mp dim (f ≫ p i)
  obtain ⟨b,hb⟩ := (cover_radical k i (f - t • 𝟙 _)).mp (by
    rw [Preadditive.sub_comp,Linear.smul_comp,id_comp,ht,sub_self])
  exact ⟨t,b,by rw [hb,add_sub_cancel]⟩

theorem radical_product {n : ℕ} (hn : n ≤ 2) {X Y Z : M}
    (a : X ⟶ (R).obj Y) (b : Y ⟶ (R).obj Z) :
    (a ≫ inc k Y) ≫ (b ≫ inc k Z) ≫ proj k n Z = 0 := by
  have h := (quotient_iff k 2 (proj k n Z)).mp (monotone k hn _ (tau_mem k (stage k n) Z))
  change ((𝟙 _ ≫ inc k ((R).obj Z)) ≫ inc k Z) ≫ proj k n Z = 0 at h
  rw [id_comp,assoc] at h
  rw [assoc,← assoc (inc k Y),← assoc (inc k Y),← natural,assoc,assoc,h,comp_zero,comp_zero]

end CatLib.Loewy
