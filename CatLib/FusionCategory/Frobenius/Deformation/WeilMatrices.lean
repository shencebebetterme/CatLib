/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:24:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.BoundedReduction

/-! # Integral matrices for the geometric group and its Frobenius transport
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module IsLocalRing Filter Topology
variable {R K V I D : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D] {G : Type} [Group G] [TopologicalSpace G]
    [IsLocalRing R] {L : MRep G D R} {ρ : Representation K G V}

structure WeilMatrices (I : Type) [Fintype I] [DecidableEq I]
    (O : Subalgebra R K) (ρ : Representation K G V) (T : End K V) where
  basis : Basis I K V
  geo : MRep G I O
  turn : Matrix I I O
  geometric : ∀ x, O.val.toRingHom.mapMatrix (geo x) = LinearMap.toMatrixAlgEquiv basis (ρ x)
  lift : O.val.toRingHom.mapMatrix turn = LinearMap.toMatrixAlgEquiv basis T
  normalized : turn.det = 1
  locally : ∀ n x, ∀ᶠ y in 𝓝 x, (cutMap O n).mapMatrix (geo y) = (cutMap O n).mapMatrix (geo x)
  powers : ∀ n, (range fun m : ℕ => (cutMap O n).mapMatrix turn ^ m).Finite

omit [DecidableEq I] in
theorem finite_matrices {X A : Type} {B : X → Matrix I I A}
    (h : ∀ i j, (range fun x => B x i j).Finite) : (range B).Finite := by
  let S := {f : I → I → A | ∀ i, f i ∈ {v : I → A | ∀ j, v j ∈ range fun x => B x i j}}
  have f : S.Finite := Set.Finite.pi' fun i => Set.Finite.pi' (h i)
  apply (f.image Matrix.of).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨fun i j => B x i j,fun i j => ⟨x,rfl⟩,rfl⟩

variable [IsNoetherianRing R] {O : Subalgebra R K}

theorem cut_geometric (t : Adic L) (c : Coefficients (scalar (algebraMap R K) L) ρ)
    {b : Basis I K V} {B : G → Matrix I I O}
    (m : ∀ g, O.val.toRingHom.mapMatrix (B g) = LinearMap.toMatrixAlgEquiv b (ρ g))
    (n : ℕ) (x : G) :
    ∀ᶠ y in 𝓝 x, (cutMap O n).mapMatrix (B y) = (cutMap O n).mapMatrix (B x) := by
  refine Filter.Eventually.mono (eventually_all.mpr (fun i => eventually_all.mpr
    (fun j => ?_))) (fun _ hh => Matrix.ext hh)
  apply Bounded.cut (u := fun x => B x i j)
  have e : (fun x => (B x i j : K)) =
      fun x => (b.coord i).comp (LinearMap.applyₗ (b j)) (ρ x) :=
    funext fun x => (Matrix.ext_iff.mpr (m x) i j).trans
      (LinearMap.toMatrixAlgEquiv_apply _ _ _ _)
  rw [e]
  exact c.linear t _

theorem cut_powers [Finite (ResidueField R)] [Module R V] [IsScalarTower R K V]
    {b : Basis I K V} {B : Matrix I I O} {T : End K V}
    (m : O.val.toRingHom.mapMatrix B = LinearMap.toMatrixAlgEquiv b T)
    (M : Submodule R V) (f : M.FG) (u : ∀ i, b i ∈ M)
    (t : ∀ v ∈ M, T v ∈ M) (n : ℕ) :
    (range fun k : ℕ => (cutMap O n).mapMatrix B ^ k).Finite := by
  simp_rw [← map_pow]
  apply finite_matrices
  intro i j
  let a := (b.coord i).restrictScalars R
  apply cut_finite O (u := fun k : ℕ => (B ^ k) i j) _ (f.map a)
  intro k
  have v : (T ^ k) (b j) ∈ M := by
    induction k with
    | zero => simpa using u j
    | succ k ih => rw [pow_succ',End.mul_apply]; exact t _ ih
  refine ⟨_,v,?_⟩
  have w : O.val.toRingHom.mapMatrix (B ^ k) = LinearMap.toMatrixAlgEquiv b (T^k) := by
    rw [map_pow,m,map_pow]
  exact ((Matrix.ext_iff.mpr w i j).trans (LinearMap.toMatrixAlgEquiv_apply _ _ _ _)).symm

end CatLib.Frobenius.Deformation
