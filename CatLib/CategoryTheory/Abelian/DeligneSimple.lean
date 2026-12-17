/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:11:54 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import CatLib.CategoryTheory.Abelian.DeligneExteriorExact

/-! # Simple objects in a locally finite Deligne product

If one factor is split, maps to pairs of simples can be made pure by
restricting one source variable. This detects simplicity and lets us
refine epimorphisms onto simples by exterior epimorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v w t l

section

variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]

/-- A right exact functor on a length category is detected by simples,
even when applied to the source of a map into an arbitrary object. -/
theorem HasFiniteLength.exists_simple_map {X : C} (finite : HasFiniteLength X)
    (F : C ⥤ E) [F.Additive] [PreservesFiniteColimits F] {Z : E}
    (f : F.obj X ⟶ Z) (nf : f ≠ 0) :
    ∃ (S : C) (_ : Simple S) (g : F.obj S ⟶ Z), g ≠ 0 := by
  obtain ⟨s⟩ := finite
  induction s with
  | zero hx => exact (nf ((F.map_isZero hx).eq_zero_of_src f)).elim
  | snoc S hs simple prev ih =>
    by_cases h : F.map S.f ≫ f = 0
    · obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc'
        (CokernelCofork.mapIsColimit _ hs.gIsCokernel F) f h
      change F.map S.g ≫ g = f at hg
      refine ⟨S.X₃, simple, g, fun e => nf ?_⟩
      rw [← hg, e, comp_zero]
    · exact ih _ h

end

namespace DeligneTensorProduct
variable {k : Type l} [Field k]
    {C : Type u} {D : Type w} {E : Type t} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
local notation "J" => T.tensor.obj

/-- In a product of length categories, exterior pairs of simples detect zero objects. -/
theorem exists_map_simple_pair [LocallyFinite k C] [LocallyFinite k D] {Z : E}
    (nz : ¬ IsZero Z) :
    ∃ (X : C) (Y : D) (_ : Simple X) (_ : Simple Y) (f : (J).obj (X,Y) ⟶ Z), f ≠ 0 := by
  obtain ⟨P,Q,f,nf⟩ : ∃ (P : C) (Q : D) (f : (J).obj (P,Q) ⟶ Z), f ≠ 0 := by
    by_contra! h
    exact nz (T.isZero_of_hom_from_exterior h)
  let F := Prod.sectL C Q ⋙ J
  let : F.Additive := T.tensor.additiveLeft Q
  let : PreservesFiniteColimits F := (T.tensor.property.1 Q).1
  obtain ⟨X,sX,g,ng⟩ := (LocallyFinite.finite_length (k := k) P).exists_simple_map F f nf
  let G := Prod.sectR X D ⋙ J
  let : G.Additive := T.tensor.additiveRight X
  let : PreservesFiniteColimits G := (T.tensor.property.2 X).1
  obtain ⟨Y,sY,h,nh⟩ := (LocallyFinite.finite_length (k := k) Q).exists_simple_map G g ng
  exact ⟨X,Y,sX,sY,h,nh⟩

/-- Between two simples in a split category, any tensor with a second
Hom space is a pure tensor, by Schur's lemma. -/
private theorem pure_of_simple (c : IsSplit k C) {P X : C} [Simple P] [Simple X] {Q Y : D}
    (z : (P ⟶ X) ⊗[k] (Q ⟶ Y)) :
    ∃ (x : P ⟶ X) (y : Q ⟶ Y), z = x ⊗ₜ[k] y := by
  by_cases h : ∃ f : P ⟶ X, f ≠ 0
  · obtain ⟨f,nf⟩ := h
    have := isIso_of_hom_simple nf
    have dim : Module.finrank k (P ⟶ X) = 1 := by
      let e := AlgEquiv.ofBijective (Algebra.ofId k (End X)) (c X)
      rw [(Linear.homCongr k (asIso f) (Iso.refl X)).finrank_eq,
        ← (End.linearEquiv (R := k) (X := X)).finrank_eq, ← e.toLinearEquiv.finrank_eq,
        Module.finrank_self]
    refine ⟨f, ?_⟩
    induction z with
    | tmul x y =>
      obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' f nf).mp dim x
      exact ⟨r • y, by rw [← hr, TensorProduct.smul_tmul]⟩
    | add z w hz hw =>
      obtain ⟨a,ha⟩ := hz
      obtain ⟨b,hb⟩ := hw
      exact ⟨a + b, by rw [ha,hb,TensorProduct.tmul_add]⟩
  · push Not at h
    refine ⟨0, 0, ?_⟩
    rw [TensorProduct.zero_tmul]
    induction z with
    | tmul x y => rw [h x, TensorProduct.zero_tmul]
    | add z w hz hw => rw [hz,hw,add_zero]

variable {X : C} {Y : D} [Simple X] [Simple Y]

omit [Simple Y] in
/-- Restricting the first variable of a nonzero map to a pair of simples
makes it a nonzero pure tensor. If the map vanishes on the penultimate
term of a composition series, descend to the simple quotient. -/
theorem exists_pure_restriction (c : IsSplit k C) {P : C} (length : HasFiniteLength P)
    {Q : D} (f : (J).obj (P,Q) ⟶ (J).obj (X,Y)) (nf : f ≠ 0) :
    ∃ (U : C) (i : U ⟶ P) (x : U ⟶ X) (y : Q ⟶ Y),
      (J).map (i ×ₘ 𝟙 Q) ≫ f = (J).map (x ×ₘ y) ∧ (J).map (x ×ₘ y) ≠ 0 := by
  let F := Prod.sectL C Q ⋙ J
  let : F.Additive := T.tensor.additiveLeft Q
  let : PreservesFiniteColimits F := (T.tensor.property.1 Q).1
  obtain ⟨s⟩ := length
  induction s with
  | zero hx => exact (nf ((F.map_isZero hx).eq_zero_of_src f)).elim
  | snoc S hs simple prev ih =>
    by_cases h : F.map S.f ≫ f = 0
    · obtain ⟨g,hg⟩ := CokernelCofork.IsColimit.desc'
        (CokernelCofork.mapIsColimit _ hs.gIsCokernel F) f h
      change (J).map (S.g ×ₘ 𝟙 Q) ≫ g = f at hg
      obtain ⟨z,hz⟩ := (T.exteriorHomEquiv S.X₃ X Q Y).surjective g
      obtain ⟨x,y,rfl⟩ := pure_of_simple c z
      have eq : (J).map ((S.g ≫ x) ×ₘ y) = f := by
        rw [← hg, ← hz, exteriorHomEquiv_tmul, ← Functor.map_comp]
        simp
      exact ⟨_,𝟙 _,S.g ≫ x,y,by rw [show 𝟙 S.X₂ ×ₘ 𝟙 Q = 𝟙 (S.X₂,Q) from rfl,
        (J).map_id, Category.id_comp, eq],eq ▸ nf⟩
    · obtain ⟨U,i,x,y,hi,nxy⟩ := ih _ h
      refine ⟨U,i ≫ S.f,x,y,?_,nxy⟩
      change (J).map (i ×ₘ 𝟙 Q) ≫ (J).map (S.f ×ₘ 𝟙 Q) ≫ f = _ at hi
      simpa [← Category.assoc, ← Functor.map_comp] using hi

variable [LocallyFinite k C]

/-- Every nonzero arrow into a pair of simples admits an exterior epimorphism
factoring through it. Only the first factor needs to be split. -/
theorem exists_epi_pair_factor (c : IsSplit k C) {W : E} (p : W ⟶ (J).obj (X,Y)) (np : p ≠ 0) :
    ∃ (P : C) (Q : D) (x : P ⟶ X) (y : Q ⟶ Y) (a : (J).obj (P,Q) ⟶ W),
      Epi x ∧ Epi y ∧ a ≫ p = (J).map (x ×ₘ y) := by
  obtain ⟨R,Q,b,nb⟩ : ∃ (R : C) (Q : D) (b : (J).obj (R,Q) ⟶ W), b ≫ p ≠ 0 := by
    by_contra! h
    exact np (T.exterior_hom_ext p 0 fun R Q b => by rw [h,comp_zero])
  obtain ⟨P,i,x,y,eq,nxy⟩ := T.exists_pure_restriction c
    (LocallyFinite.finite_length (k := k) R) (b ≫ p) nb
  have nz : x ⊗ₜ[k] y ≠ 0 := by
    intro h
    apply nxy
    rw [← T.exteriorHomEquiv_tmul, h, map_zero]
  have nx : x ≠ 0 := by intro h; exact nz (by rw [h,TensorProduct.zero_tmul])
  have ny : y ≠ 0 := by intro h; exact nz (by rw [h,TensorProduct.tmul_zero])
  exact ⟨P,Q,x,y,(J).map (i ×ₘ 𝟙 Q) ≫ b,epi_of_nonzero_to_simple nx,
    epi_of_nonzero_to_simple ny,by rw [Category.assoc,eq]⟩

omit [Simple X] [Simple Y] [LocallyFinite k C] in
/-- Factor the exterior product of two arrows through the mixed pair. -/
theorem map_pair_eq {P : C} {Q : D} (x : P ⟶ X) (y : Q ⟶ Y) :
    (J).map (x ×ₘ y) =
      (Prod.sectL C Q ⋙ J).map x ≫ (Prod.sectR X D ⋙ J).map y := by
  change _ = (J).map (x ×ₘ 𝟙 Q) ≫ (J).map (𝟙 X ×ₘ y)
  simp [← Functor.map_comp]

variable [LocallyFinite k D]

/-- An exterior pair of simples is simple in the locally finite case if the
first factor is split. -/
theorem simple_pair (c : IsSplit k C) (X : C) (Y : D) [Simple X] [Simple Y] :
    Simple ((J).obj (X,Y)) := by
  constructor
  intro W p mono
  constructor
  · intro iso zero
    have : Nontrivial ((J).obj (X,Y) ⟶ (J).obj (X,Y)) := by
      apply Module.nontrivial_of_finrank_pos (R := k)
      rw [← (T.exteriorHomEquiv X X Y Y).finrank_eq, Module.finrank_tensorProduct]
      have : Nontrivial (X ⟶ X) := nontrivial_of_ne _ _ (id_nonzero X)
      have : Nontrivial (Y ⟶ Y) := nontrivial_of_ne _ _ (id_nonzero Y)
      exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
    obtain ⟨a, ha⟩ := exists_ne (0 : (J).obj (X,Y) ⟶ (J).obj (X,Y))
    have h : 𝟙 ((J).obj (X,Y)) = 0 := by simpa [zero] using (IsIso.inv_hom_id p).symm
    exact ha ((IsZero.iff_id_eq_zero _).mpr h |>.eq_zero_of_src a)
  · intro np
    obtain ⟨P,Q,x,y,a,ex,ey,eq⟩ := T.exists_epi_pair_factor c p np
    let : PreservesFiniteColimits (Prod.sectL C Q ⋙ J) := (T.tensor.property.1 Q).1
    let : PreservesFiniteColimits (Prod.sectR X D ⋙ J) := (T.tensor.property.2 X).1
    have : Epi (a ≫ p) := by rw [eq,T.map_pair_eq]; infer_instance
    have := epi_of_epi a p
    exact isIso_of_mono_of_epi p

/-- Every simple in the product comes from a pair of simples. -/
theorem exists_iso_simple_pair (c : IsSplit k C) (Z : E) [Simple Z] :
    ∃ (X : C) (Y : D) (_ : Simple X) (_ : Simple Y), Nonempty ((J).obj (X,Y) ≅ Z) := by
  obtain ⟨X,Y,sX,sY,f,nf⟩ := T.exists_map_simple_pair (Z := Z)
    (fun h => id_nonzero Z (h.eq_zero_of_src _))
  have := T.simple_pair c X Y
  have := isIso_of_hom_simple nf
  exact ⟨X,Y,sX,sY,⟨asIso f⟩⟩

end DeligneTensorProduct
end CatLib
