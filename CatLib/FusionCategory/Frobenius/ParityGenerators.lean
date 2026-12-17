/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:45:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityDual
public import CatLib.FusionCategory.Grading.Extension
public import CatLib.FusionCategory.Frobenius.LocalBlockOpposite

/-! # Schur generators in the two parities -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Exchange
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {D : Cut ℂ A}
local notation "L" => LinearTensorProduct ℂ A A
local notation "P" => Pair D

/-- A cut whose two components are closed under summands in each factor
and under the twisted dual. -/
structure Admissible (D : Cut ℂ A) : Prop where
  first : Simple D.unit.left
  second : Simple D.unit.right
  summands {g x y a b} : D.allowed g ⟨x,y⟩ → Retract a x → Retract b y → D.allowed g ⟨a,b⟩
  dual (g : Bool) (x : L) : D.allowed g x → D.allowed g ((act g).obj (xᘁ : L))

namespace Pair

theorem scalars (X : P) [Simple X.val.left] [Simple X.val.right] :
    Function.Bijective (algebraMap ℂ (End X)) := by
  have nz : 𝟙 X ≠ 0 := by
    intro h
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ (id_nonzero X.val.left)
    let t := (TensorProduct.lid ℂ (X.val.right ⟶ X.val.right)).toLinearMap.comp
      (φ.rTensor (X.val.right ⟶ X.val.right))
    have e : (𝟙 X.val.left) ⊗ₜ[ℂ] (𝟙 X.val.right) = 0 := congrArg hom h
    exact id_nonzero X.val.right (by simpa [t,hφ] using congrArg t e)
  constructor
  · exact fun a b h => smul_left_injective ℂ nz (congrArg End.asHom h)
  · intro f
    suffices ∀ g : X.val ⟶ X.val, ∃ r : ℂ, r • 𝟙 X.val = g by
      obtain ⟨r,e⟩ := this (hom f.asHom)
      exact ⟨r,End.ext (ext e)⟩
    intro g
    induction g using LinearTensorProduct.hom_induction with
    | tmul a b =>
      obtain ⟨s,hs⟩ := (split_of_isAlgClosed A ℂ X.val.left).surjective (End.of a)
      obtain ⟨t,ht⟩ := (split_of_isAlgClosed A ℂ X.val.right).surjective (End.of b)
      have u : s • 𝟙 X.val.left = a := congrArg End.asHom hs
      have v : t • 𝟙 X.val.right = b := congrArg End.asHom ht
      refine ⟨s*t,?_⟩
      change (s*t) • (𝟙 X.val.left ⊗ₜ[ℂ] 𝟙 X.val.right) = a ⊗ₜ[ℂ] b
      rw [← u,← v,TensorProduct.smul_tmul_smul]
    | add _ _ h i =>
      obtain ⟨r,rfl⟩ := h
      obtain ⟨s,rfl⟩ := i
      exact ⟨r+s,add_smul _ _ _⟩

abbrev Labels (D : Cut ℂ A) :=
  {t : Bool × SimpleClass A × SimpleClass A // D.allowed t.1 ⟨t.2.1.rep,t.2.2.rep⟩}

instance : Finite (Labels D) := by
  let := SimpleClass.fintype ℂ A
  unfold Labels
  infer_instance

def label (i : Labels D) : P := ⟨i.val.1,_,i.property⟩

theorem orthogonal {i j : Labels D} (ne : i ≠ j) (f : label i ⟶ label j) : f = 0 := by
  by_cases e : i.val.1 = j.val.1
  · apply ext
    rw [hom_zero]
    induction hom f using LinearTensorProduct.hom_induction with
    | tmul a b =>
      by_cases ha : a = 0
      · subst a
        exact TensorProduct.zero_tmul _ _
      by_cases hb : b = 0
      · subst b
        exact TensorProduct.tmul_zero _ _
      have eq {i j : SimpleClass A} {x : i.rep ⟶ j.rep} (h : x ≠ 0) : i = j := by
        let := isIso_of_hom_simple h
        simpa using SimpleClass.of_eq_iff.mpr ⟨asIso x⟩
      exact (ne (Subtype.ext (Prod.ext e (Prod.ext (eq ha) (eq hb))))).elim
    | add _ _ h g => rw [h,g,add_zero]
  · exact off e f

theorem summands (x : A) :
    ∃ (n : ℕ) (v : Fin n → SimpleClass A) (p : ∀ i, Retract (v i).rep x),
      ∑ i, (p i).r ≫ (p i).i = 𝟙 x := by
  obtain ⟨n,v,⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := ℂ) x).exists_rep_decomposition
  let W (i : Fin n) := (v i).rep
  let p (i : Fin n) : Retract (W i) x :=
    ⟨biproduct.ι W i ≫ e.inv, e.hom ≫ biproduct.π W i, by simp⟩
  refine ⟨n,v,p,?_⟩
  simp only [p,Category.assoc,← Preadditive.comp_sum]
  simp_rw [← Category.assoc (biproduct.π W _) (biproduct.ι W _) e.inv]
  rw [← Preadditive.sum_comp,biproduct.total,Category.id_comp,Iso.hom_inv_id]

def proj {X Y : P} : (X ⟶ Y) →+ (X.val ⟶ Y.val) := (maps X Y).subtype.toAddMonoidHom

def generators (d : Admissible D) : SchurGenerators ℂ (Labels D) P where
  obj := label
  scalars i := by
    let : Simple (label i).val.left := inferInstanceAs (Simple i.val.2.1.rep)
    let : Simple (label i).val.right := inferInstanceAs (Simple i.val.2.2.rep)
    exact scalars _
  orthogonal := orthogonal
  generate X := by
    obtain ⟨n,v,p,hp⟩ := summands X.val.left
    obtain ⟨m,w,q,hq⟩ := summands X.val.right
    let a (i : Fin n × Fin m) : Labels D :=
      ⟨(X.deg,v i.1,w i.2),d.summands X.ok (p i.1) (q i.2)⟩
    let r (i : Fin n × Fin m) : X ⟶ label (a i) :=
      lift rfl ((p i.1).r ⊗ₜ[ℂ] (q i.2).r)
    let j (i : Fin n × Fin m) : label (a i) ⟶ X :=
      lift rfl ((p i.1).i ⊗ₜ[ℂ] (q i.2).i)
    let e := (Fintype.equivFin (Fin n × Fin m)).symm
    refine ⟨_,a ∘ e,fun t => r (e t),fun t => j (e t),?_⟩
    refine (Equiv.sum_comp e (fun i => r i ≫ j i)).trans ?_
    apply ext
    change proj _ = _
    rw [map_sum,Fintype.sum_prod_type]
    change ∑ i, ∑ l, ((p i).r ≫ (p i).i) ⊗ₜ[ℂ] ((q l).r ≫ (q l).i) =
      𝟙 X.val.left ⊗ₜ[ℂ] 𝟙 X.val.right
    simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul,hp,hq]

end Pair
end CatLib.Frobenius.Exchange
