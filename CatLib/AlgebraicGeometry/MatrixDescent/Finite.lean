/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:19:41 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MatrixDescent.Change
public import CatLib.AlgebraicGeometry.IndependentSpecialization

/-! # Specialization of a finite diagram

Specialize the intertwining equations, including the finitely many
matrix entries of the intertwiners and their inverses. The source
copy of the diagram stays fixed and the target becomes rational.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine.MatrixDescent

open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {d : ι → ℕ} {K L : Type*} [Field K] [Field L]

/-- A partially defined field homomorphism, viewed as a specialization
of functions on one point. -/
def Specialization.atPoint (D : Subring L) (q : D →+* K) : Specialization Unit L K := by
  let e := Pi.evalRingHom (fun _ : Unit => L) ()
  let S := D.comap e
  exact ⟨S,q.comp ((e.comp S.subtype).codRestrict D fun x => x.property)⟩

variable {k : Type*} [Field k] [Algebra k K] [Algebra k L] [IsAlgClosed k] [IsAlgClosed K]
    (σ τ : K →ₐ[k] L)
    (inj : Function.Injective (Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _)))

include inj

/-- One change of coordinates suffices to make the given finite
collection of arrows rational. -/
theorem finite_rational (x : ι) (D : Finset (Arrow d K))
    (h : (comparisons σ.toRingHom τ.toRingHom D).Nonempty) :
    ∃ f : Frames d K, ∀ a ∈ D, ∀ i j, ∃ b : k, a.change f i j = algebraMap k K b := by
  classical
  obtain ⟨g,hg⟩ := h
  let coeff (a : Arrow d K) :=
    Set.range fun p : a.cod.index d × a.dom.index d => a.mat p.1 p.2
  let s := ⋃ a ∈ (↑D : Set (Arrow d K)), coeff a
  have hs : s.Finite := D.finite_toSet.biUnion fun _ _ => Set.finite_range _
  let v := fun _ : Unit => g
  let t := (fun z : Unit → L => z ()) '' entries v (objects x D)
  have ht : t.Finite := (entries_finite _ _).image _
  obtain ⟨B,q,hB,first,second⟩ := specialize_independent σ τ inj hs.toFinset ht.toFinset
  let p := Specialization.atPoint B q
  have hin : entries v (objects x D) ⊆ p.domain := by
    intro z hz
    exact hB (ht.mem_toFinset.mpr ⟨z,hz,rfl⟩)
  obtain ⟨f,hf⟩ := p.exists_frames _ hin
  refine ⟨f,fun a ha => ?_⟩
  have e : p.MatrixEval (fun _ => a.mat.map σ.toRingHom) a.mat := by
    intro i j
    exact first (a.mat i j)
  have rational (i : a.cod.index d) (j : a.dom.index d) :
      ∃ b : k, p.Evaluates (fun _ => τ (a.mat i j)) (algebraMap k K b) :=
    second _ (hs.mem_toFinset.mpr
      (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,⟨(i,j),rfl⟩⟩⟩))
  choose r hr using rational
  let M := Matrix.of fun i j => algebraMap k K (r i j)
  have w : a.cod.matrix f * a.mat = M * a.dom.matrix f :=
    p.intertwines a (support_sub x a ha) hf (σ := σ.toRingHom) (τ := τ.toRingHom)
      (fun _ => hg a ha) e hr
  have eq : a.change f = M := by
    rw [Arrow.change,w,Matrix.mul_assoc,← Slot.matrix_mul,mul_inv_cancel,
      Slot.matrix_one,Matrix.mul_one]
  rw [eq]
  exact fun i j => ⟨r i j,rfl⟩

/-- In particular the comparison may be chosen as the transition
between the two copies of a single system of bases. -/
theorem finite_transition (x : ι) (D : Finset (Arrow d K))
    (h : (comparisons σ.toRingHom τ.toRingHom D).Nonempty) :
    ∃ f : Frames d K, transition σ.toRingHom τ.toRingHom f ∈
      comparisons σ.toRingHom τ.toRingHom D := by
  obtain ⟨f,hf⟩ := finite_rational σ τ inj x D h
  refine ⟨f,fun a ha => (intertwines_iff _ _ _ _).mpr ?_⟩
  ext i j
  obtain ⟨b,hb⟩ := hf a ha i j
  change σ (a.change f i j) = τ (a.change f i j)
  rw [hb,σ.commutes,τ.commutes]

end CatLib.Affine.MatrixDescent
