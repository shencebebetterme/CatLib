/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/BMW/BaseChange, Lemmas/BMW/GenericFreeness.
-/
module

public import CatLib.BraidGroup.BMW.MarkovFamily
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.TensorProduct.Maps
public import CatLib.RepresentationTheory.Deformation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Change of the base ring for Birman–Murakami–Wenzl algebras and Markov families

A ring homomorphism `f : R →+* S` induces ring homomorphisms
`CatLib.BMWAlgebra R a z n →+* CatLib.BMWAlgebra S (f a) (f z) n` (`CatLib.BMWAlgebra.mapRingHom`), and for an
`R`-algebra `S` there are comparison maps
`CatLib.BMWAlgebra S (f a) (f z) n →ₐ[S] S ⊗[R] CatLib.BMWAlgebra R a z n` (`CatLib.BMWAlgebra.toBaseChange`).
With them Markov families are pulled back along `f` (`IsMarkovFamily.exists_of_ringHom`),
assembled over a product of rings (`IsMarkovFamily.exists_pi`) and extended to `S`
(`IsMarkovFamily.exists_baseChange`).
-/

open scoped TensorProduct

namespace CatLib.BMWAlgebra

universe u v w

section Map

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) (a z : Rˣ) (n : ℕ)

/-- The loop value is compatible with ring homomorphisms. -/
theorem map_delta :
    f (delta a z) = delta (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) := by
  simp [delta]

/-- The ring homomorphism between Birman–Murakami–Wenzl algebras induced by a ring homomorphism
of the base rings; it sends generators to generators. -/
noncomputable def mapRingHom :
    CatLib.BMWAlgebra R a z n →+*
      CatLib.BMWAlgebra S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n :=
  letI : Algebra R (CatLib.BMWAlgebra S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) :=
    Algebra.compHom _ f
  (lift a z (fun i => g _ _ i) (fun i => e _ _ i)
    (fun i => skein _ _ i)
    (fun _ _ hij => g_braid _ _ _ _ hij) (fun _ _ hij => g_comm _ _ _ _ hij)
    (fun _ _ hij => e_e_e _ _ _ _ hij)
    (fun _ _ hij => g_g_e _ _ _ _ hij) (fun _ _ hij => e_g_g _ _ _ _ hij)
    (fun i => g_mul_e _ _ i)
    (fun i => e_mul_g _ _ i)
    (fun _ _ hij => e_g_e _ _ _ _ hij) :
    CatLib.BMWAlgebra R a z n →ₐ[R]
      CatLib.BMWAlgebra S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n).toRingHom

/-- The induced map sends a crossing generator to the crossing generator with the same index. -/
@[simp]
theorem mapRingHom_g (i : Fin (n - 1)) :
    mapRingHom f a z n (g a z i : CatLib.BMWAlgebra R a z n) =
      (g (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) i : CatLib.BMWAlgebra S _ _ n) := by
  let _ : Algebra R (CatLib.BMWAlgebra S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) :=
    Algebra.compHom _ f
  exact lift_g ..

/-- The induced map sends the inverse of a crossing generator to the inverse of the crossing
generator with the same index. -/
@[simp]
theorem mapRingHom_g_inv (i : Fin (n - 1)) :
    mapRingHom f a z n (((g a z i)⁻¹ : (CatLib.BMWAlgebra R a z n)ˣ) : CatLib.BMWAlgebra R a z n) =
      (((g (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) i)⁻¹ : (CatLib.BMWAlgebra S _ _ n)ˣ) :
        CatLib.BMWAlgebra S _ _ n) := by
  let _ : Algebra R (CatLib.BMWAlgebra S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) :=
    Algebra.compHom _ f
  exact lift_g_inv ..

/-- The induced map sends a cup–cap generator to the cup–cap generator with the same index. -/
@[simp]
theorem mapRingHom_e (i : Fin (n - 1)) :
    mapRingHom f a z n (e a z i) =
      e (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) i := by
  let _ : Algebra R (CatLib.BMWAlgebra S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) :=
    Algebra.compHom _ f
  exact lift_e ..

/-- The induced map is semilinear over the homomorphism of the base rings. -/
theorem mapRingHom_smul (r : R) (x : CatLib.BMWAlgebra R a z n) :
    mapRingHom f a z n (r • x) = f r • mapRingHom f a z n x := by
  let _ : Algebra R (CatLib.BMWAlgebra S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) :=
    Algebra.compHom _ f
  exact map_smul (lift a z (fun i => g _ _ i) (fun i => e _ _ i) _ _ _ _ _ _ _ _ _ :
    CatLib.BMWAlgebra R a z n →ₐ[R]
      CatLib.BMWAlgebra S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) r x

/-- The induced map sends a scalar to its image under the homomorphism of the base rings. -/
theorem mapRingHom_algebraMap (r : R) :
    mapRingHom f a z n (algebraMap R _ r) = algebraMap S _ (f r) := by
  rw [Algebra.algebraMap_eq_smul_one, mapRingHom_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- The maps induced by a ring homomorphism of the base rings commute with the tower. -/
theorem mapRingHom_incl {m : ℕ} (h : m ≤ n) (x : CatLib.BMWAlgebra R a z m) :
    mapRingHom f a z n (incl a z h x) = incl _ _ h (mapRingHom f a z m x) := by
  induction x using CatLib.BMWAlgebra.induction with
  | algebraMap r => simp [mapRingHom_algebraMap]
  | g i => simp [incl_g]
  | g_inv i => simp [incl_g_inv]
  | e i => simp [incl_e]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

end Map

section Pullback

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) (a z : Rˣ)
  {M : Type w} [CommRing M] [Algebra S M] [Algebra R M]

/-- A Markov family over `S` pulls back along a ring homomorphism `f : R →+* S` to a Markov family
over `R` with the same values, when `R` acts on the values through `f`. -/
theorem IsMarkovFamily.exists_of_ringHom (hsm : ∀ (r : R) (m : M), r • m = f r • m)
    {τ' : ∀ n, CatLib.BMWAlgebra S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n →ₗ[S] M}
    (h : IsMarkovFamily _ _ τ') :
    ∃ τ : ∀ n, CatLib.BMWAlgebra R a z n →ₗ[R] M, IsMarkovFamily a z τ := by
  refine ⟨fun n =>
    { toFun := fun x => τ' n (mapRingHom f a z n x)
      map_add' := fun x y => by simp
      map_smul' := fun r x => by simp [mapRingHom_smul, hsm] }, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.one
  · intro n x
    simpa [mapRingHom_incl] using h.tower n _
  · intro n x y
    simpa using h.comm n _ _
  · intro n x
    have := h.mul_g n (mapRingHom f a z (n + 1) x)
    simpa [mapRingHom_incl, hsm, map_delta] using this
  · intro n x
    have := h.mul_g_inv n (mapRingHom f a z (n + 1) x)
    simpa [mapRingHom_incl, hsm, map_delta] using this
  · intro n x
    have := h.mul_e n (mapRingHom f a z (n + 1) x)
    simpa [mapRingHom_incl, hsm, map_delta] using this

end Pullback

section Pi

variable {ι : Type*} {F : Type v} [CommRing F] (a z : ι → Fˣ)

/-- Markov families over a ring `F`, one for each parameter in a family, assemble to a Markov
family over the product ring, for the units whose components are the given parameters. -/
theorem IsMarkovFamily.exists_pi
    (h : ∀ m, ∃ τ : ∀ n, CatLib.BMWAlgebra F (a m) (z m) n →ₗ[F] F, IsMarkovFamily (a m) (z m) τ) :
    ∃ τ : ∀ n, CatLib.BMWAlgebra (ι → F) (MulEquiv.piUnits.symm a) (MulEquiv.piUnits.symm z) n →ₗ[ι → F]
      (ι → F), IsMarkovFamily _ _ τ := by
  set aP : (ι → F)ˣ := MulEquiv.piUnits.symm a with haP
  set zP : (ι → F)ˣ := MulEquiv.piUnits.symm z with hzP
  let ev : ∀ m : ι, (ι → F) →+* F := fun m => Pi.evalRingHom (fun _ => F) m
  have ha : ∀ m, Units.map (ev m : (ι → F) →* F) aP = a m := fun m => by ext; rfl
  have hz : ∀ m, Units.map (ev m : (ι → F) →* F) zP = z m := fun m => by ext; rfl
  have h' : ∀ m, ∃ τ : ∀ n, CatLib.BMWAlgebra F (Units.map (ev m : (ι → F) →* F) aP)
      (Units.map (ev m : (ι → F) →* F) zP) n →ₗ[F] F, IsMarkovFamily _ _ τ := fun m => by
    rw [ha, hz]; exact h m
  choose τ hτ using h'
  refine ⟨fun n =>
    { toFun := fun x m => τ m n (mapRingHom (ev m) aP zP n x)
      map_add' := fun x y => by funext m; simp
      map_smul' := fun r x => by funext m; simp [mapRingHom_smul, ev] }, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext m
    simpa using (hτ m).one
  · intro n x
    funext m
    simpa [mapRingHom_incl] using (hτ m).tower n _
  · intro n x y
    funext m
    simpa using (hτ m).comm n _ _
  · intro n x
    funext m
    have := (hτ m).mul_g n (mapRingHom (ev m) aP zP (n + 1) x)
    rw [← map_delta] at this
    simpa [mapRingHom_incl, ev] using this
  · intro n x
    funext m
    have := (hτ m).mul_g_inv n (mapRingHom (ev m) aP zP (n + 1) x)
    rw [← map_delta] at this
    simpa [mapRingHom_incl, ev] using this
  · intro n x
    funext m
    have := (hτ m).mul_e n (mapRingHom (ev m) aP zP (n + 1) x)
    rw [← map_delta] at this
    simpa [mapRingHom_incl, ev] using this

end Pi

section BaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] (a z : Rˣ) (n : ℕ)

/-- The comparison map from the Birman–Murakami–Wenzl algebra over an `R`-algebra `S` to the
base change of the algebra over `R`; it sends each generator `x` to `1 ⊗ x`. -/
noncomputable def toBaseChange :
    CatLib.BMWAlgebra S (Units.map (algebraMap R S : R →* S) a) (Units.map (algebraMap R S : R →* S) z) n
      →ₐ[S] S ⊗[R] CatLib.BMWAlgebra R a z n :=
  lift _ _
    (fun i => Units.map
      ((Algebra.TensorProduct.includeRight : CatLib.BMWAlgebra R a z n →ₐ[R] S ⊗[R] CatLib.BMWAlgebra R a z n) :
        CatLib.BMWAlgebra R a z n →* S ⊗[R] CatLib.BMWAlgebra R a z n) (g a z i))
    (fun i => (1 : S) ⊗ₜ[R] e a z i)
    (fun i => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        CatLib.BMWAlgebra R a z n →ₐ[R] S ⊗[R] CatLib.BMWAlgebra R a z n) (skein a z i)
      simpa [map_add, map_smul, algebraMap_smul, Algebra.TensorProduct.one_def] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        CatLib.BMWAlgebra R a z n →ₐ[R] S ⊗[R] CatLib.BMWAlgebra R a z n) (g_braid a z i j hij)
      simpa [map_mul] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        CatLib.BMWAlgebra R a z n →ₐ[R] S ⊗[R] CatLib.BMWAlgebra R a z n) (g_comm a z i j hij)
      simpa [map_mul] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        CatLib.BMWAlgebra R a z n →ₐ[R] S ⊗[R] CatLib.BMWAlgebra R a z n) (e_e_e a z i j hij)
      simpa [map_mul] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        CatLib.BMWAlgebra R a z n →ₐ[R] S ⊗[R] CatLib.BMWAlgebra R a z n) (g_g_e a z i j hij)
      simpa [map_mul] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        CatLib.BMWAlgebra R a z n →ₐ[R] S ⊗[R] CatLib.BMWAlgebra R a z n) (e_g_g a z i j hij)
      simpa [map_mul] using this)
    (fun i => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        CatLib.BMWAlgebra R a z n →ₐ[R] S ⊗[R] CatLib.BMWAlgebra R a z n) (g_mul_e a z i)
      simpa [map_mul, map_smul, algebraMap_smul] using this)
    (fun i => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        CatLib.BMWAlgebra R a z n →ₐ[R] S ⊗[R] CatLib.BMWAlgebra R a z n) (e_mul_g a z i)
      simpa [map_mul, map_smul, algebraMap_smul] using this)
    (fun i j hij => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        CatLib.BMWAlgebra R a z n →ₐ[R] S ⊗[R] CatLib.BMWAlgebra R a z n) (e_g_e a z i j hij)
      simpa [map_mul, map_smul, algebraMap_smul] using this)

/-- The comparison map sends a crossing generator `g i` to `1 ⊗ g i`. -/
@[simp]
theorem toBaseChange_g (i : Fin (n - 1)) :
    toBaseChange (S := S) a z n
      (g (Units.map (algebraMap R S : R →* S) a) (Units.map (algebraMap R S : R →* S) z) i :
        CatLib.BMWAlgebra S _ _ n) = (1 : S) ⊗ₜ[R] (g a z i : CatLib.BMWAlgebra R a z n) :=
  lift_g ..

/-- The comparison map sends the inverse of a crossing generator `g i` to `1 ⊗ (g i)⁻¹`. -/
@[simp]
theorem toBaseChange_g_inv (i : Fin (n - 1)) :
    toBaseChange (S := S) a z n
      (((g (Units.map (algebraMap R S : R →* S) a) (Units.map (algebraMap R S : R →* S) z) i)⁻¹ :
        (CatLib.BMWAlgebra S _ _ n)ˣ) : CatLib.BMWAlgebra S _ _ n) =
      (1 : S) ⊗ₜ[R] (((g a z i)⁻¹ : (CatLib.BMWAlgebra R a z n)ˣ) : CatLib.BMWAlgebra R a z n) :=
  lift_g_inv ..

/-- The comparison map sends a cup–cap generator `e i` to `1 ⊗ e i`. -/
@[simp]
theorem toBaseChange_e (i : Fin (n - 1)) :
    toBaseChange (S := S) a z n
      (e (Units.map (algebraMap R S : R →* S) a) (Units.map (algebraMap R S : R →* S) z) i) =
      (1 : S) ⊗ₜ[R] e a z i :=
  lift_e ..

/-- The comparison maps to the base change commute with the tower. -/
theorem toBaseChange_incl {m : ℕ} (h : m ≤ n)
    (x : CatLib.BMWAlgebra S (Units.map (algebraMap R S : R →* S) a)
      (Units.map (algebraMap R S : R →* S) z) m) :
    toBaseChange a z n (incl _ _ h x) =
      Algebra.TensorProduct.map (AlgHom.id S S) (incl a z h) (toBaseChange a z m x) := by
  induction x using CatLib.BMWAlgebra.induction with
  | algebraMap r => simp
  | g i => simp [incl_g]
  | g_inv i => simp [incl_g_inv]
  | e i => simp [incl_e]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

variable {a z}

/-- A Markov family over `R` with values in an algebra `M` over an `R`-algebra `S` extends to a
Markov family over `S` with values in `M`, for the images of the parameters. -/
theorem IsMarkovFamily.exists_baseChange {M : Type w} [CommRing M] [Algebra S M] [Algebra R M]
    [IsScalarTower R S M] {τ : ∀ n, CatLib.BMWAlgebra R a z n →ₗ[R] M} (h : IsMarkovFamily a z τ) :
    ∃ τ' : ∀ n, CatLib.BMWAlgebra S (Units.map (algebraMap R S : R →* S) a)
      (Units.map (algebraMap R S : R →* S) z) n →ₗ[S] M, IsMarkovFamily _ _ τ' := by
  let ℓ : ∀ n, S ⊗[R] CatLib.BMWAlgebra R a z n →ₗ[S] M := fun n => (τ n).liftBaseChange S
  have hℓ : ∀ n (s : S) (x : CatLib.BMWAlgebra R a z n), ℓ n (s ⊗ₜ[R] x) = s • τ n x := fun n s x =>
    LinearMap.liftBaseChange_tmul _ _ _ _
  have hcomm : ∀ n (X Y : S ⊗[R] CatLib.BMWAlgebra R a z n), ℓ n (X * Y) = ℓ n (Y * X) := by
    intro n X Y
    induction X using TensorProduct.inductionOn with
    | add X₁ X₂ h₁ h₂ => simp [add_mul, mul_add, h₁, h₂]
    | tmul s x =>
      induction Y using TensorProduct.inductionOn with
      | add Y₁ Y₂ h₁ h₂ => simp [add_mul, mul_add, h₁, h₂]
      | tmul t y =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hℓ]
        rw [h.comm n x y, mul_comm s t]
  have hincl : ∀ n (X : S ⊗[R] CatLib.BMWAlgebra R a z n),
      ℓ (n + 1) (Algebra.TensorProduct.map (AlgHom.id S S) (incl a z (Nat.le_succ n)) X) =
        ℓ n X := by
    intro n X
    induction X using TensorProduct.inductionOn with
    | add X₁ X₂ h₁ h₂ => simp [h₁, h₂]
    | tmul s x => simp [hℓ, h.tower]
  have hmul : ∀ n (c : R) (w : CatLib.BMWAlgebra R a z (n + 2))
      (_ : ∀ x : CatLib.BMWAlgebra R a z (n + 1),
        delta a z • τ (n + 2) (incl a z (Nat.le_succ (n + 1)) x * w) = c • τ (n + 1) x)
      (X : S ⊗[R] CatLib.BMWAlgebra R a z (n + 1)),
      algebraMap R S (delta a z) • ℓ (n + 2)
        (Algebra.TensorProduct.map (AlgHom.id S S) (incl a z (Nat.le_succ (n + 1))) X *
          (1 : S) ⊗ₜ[R] w) = algebraMap R S c • ℓ (n + 1) X := by
    intro n c w hw X
    induction X using TensorProduct.inductionOn with
    | add X₁ X₂ h₁ h₂ => simp only [map_add, add_mul, smul_add, h₁, h₂]
    | tmul s x =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, hℓ]
      rw [smul_comm, algebraMap_smul, hw x, smul_comm, algebraMap_smul]
  refine ⟨fun n => ℓ n ∘ₗ (toBaseChange a z n).toLinearMap, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [Algebra.TensorProduct.one_def, hℓ, h.one]
  · intro n x
    simp [toBaseChange_incl, hincl]
  · intro n x y
    simp [hcomm n (toBaseChange a z n x)]
  · intro n x
    have := hmul n (a : R) _ (h.mul_g n) (toBaseChange a z (n + 1) x)
    simpa [toBaseChange_incl, ← map_delta] using this
  · intro n x
    have := hmul n ((a⁻¹ : Rˣ) : R) _ (h.mul_g_inv n) (toBaseChange a z (n + 1) x)
    simpa [toBaseChange_incl, ← map_delta] using this
  · intro n x
    have := hmul n 1 _ (fun x => by rw [one_smul]; exact h.mul_e n x)
      (toBaseChange a z (n + 1) x)
    simpa [toBaseChange_incl, ← map_delta] using this

end BaseChange

end CatLib.BMWAlgebra

/-!
# Generic freeness and generic semisimplicity of the Birman–Murakami–Wenzl algebra

The Birman–Murakami–Wenzl algebra on `n` strands is a finitely generated module over every base
ring (`CatLib.BMWAlgebra.finite`) and commutes with base change (`CatLib.BMWAlgebra.baseChangeEquiv`). Over a
Noetherian domain it therefore becomes free after inverting one nonzero element
(`CatLib.BMWAlgebra.exists_free_localizationAway`), and the deformation principle of
`CatLib.RepresentationTheory.Deformation` applies on the free locus: if the parameters at which the
algebra over a field of characteristic zero is semisimple with a centre of a given dimension are
Zariski dense, then they contain the complement of the zeros of one nonzero polynomial.

## Main results

* `CatLib.BMWAlgebra.baseChangeEquiv`, `CatLib.BMWAlgebra.exists_basis_mapRingHom`: the algebra over an
  `R`-algebra `S` is the base change of the algebra over `R`, and the map induced by a ring
  homomorphism carries bases to bases.
* `CatLib.BMWAlgebra.exists_free_localizationAway`: generic freeness over a Noetherian domain.
* `CatLib.BMWAlgebra.exists_forall_isSemisimpleRing_and_finrank_center_of_dense`: over a Noetherian
  domain of parameters, a dense set of points with semisimple fibres whose centres have a given
  dimension contains the complement of the zeros of one nonzero function.
* `CatLib.BMWAlgebra.exists_forall_isSemisimpleRing_and_finrank_center`: the same for pairs of nonzero
  parameters and a polynomial in two variables.
* `CatLib.BMWAlgebra.generic_semisimple_classification_of_dense`: the resulting classification of the
  simple modules over an algebraically closed field.
-/

open scoped TensorProduct

namespace CatLib.BMWAlgebra

universe u v w

section BaseChangeEquiv

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] (a z : Rˣ) (n : ℕ)

/-- The map from the base change of the Birman–Murakami–Wenzl algebra over `R` to the algebra
over an `R`-algebra `S`, sending `s ⊗ x` to `s` times the image of `x`. -/
noncomputable def ofBaseChange :
    S ⊗[R] CatLib.BMWAlgebra R a z n →ₐ[S]
      CatLib.BMWAlgebra S (Units.map (algebraMap R S : R →* S) a)
        (Units.map (algebraMap R S : R →* S) z) n :=
  letI : Algebra R (CatLib.BMWAlgebra S (Units.map (algebraMap R S : R →* S) a)
      (Units.map (algebraMap R S : R →* S) z) n) := Algebra.compHom _ (algebraMap R S)
  haveI : IsScalarTower R S (CatLib.BMWAlgebra S (Units.map (algebraMap R S : R →* S) a)
      (Units.map (algebraMap R S : R →* S) z) n) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  Algebra.TensorProduct.lift (Algebra.ofId S _)
    { toRingHom := mapRingHom (algebraMap R S) a z n
      commutes' := fun r => mapRingHom_algebraMap _ a z n r }
    (fun x _ => Algebra.commute_algebraMap_left x _)

/-- The value of the map from the base change on a pure tensor. -/
theorem ofBaseChange_tmul (s : S) (x : CatLib.BMWAlgebra R a z n) :
    ofBaseChange a z n (s ⊗ₜ[R] x) = s • mapRingHom (algebraMap R S) a z n x := by
  rw [Algebra.smul_def]
  rfl

/-- The comparison map after the map from the base change is the identity. -/
theorem toBaseChange_comp_ofBaseChange :
    (toBaseChange (S := S) a z n).comp (ofBaseChange a z n) = AlgHom.id S _ := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro s
    simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      ofBaseChange_tmul, map_one, map_smul, AlgHom.coe_id, id_eq]
    show s • ((1 : S) ⊗ₜ[R] (1 : CatLib.BMWAlgebra R a z n)) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · apply algHom_ext a z
    · intro i
      simp [ofBaseChange_tmul]
    · intro i
      simp [ofBaseChange_tmul]

/-- The map from the base change after the comparison map is the identity. -/
theorem ofBaseChange_comp_toBaseChange :
    (ofBaseChange (S := S) a z n).comp (toBaseChange a z n) = AlgHom.id S _ := by
  apply algHom_ext
  · intro i
    simp [ofBaseChange_tmul]
  · intro i
    simp [ofBaseChange_tmul]

/-- The Birman–Murakami–Wenzl algebra over an `R`-algebra `S` is the base change of the algebra
over `R`. -/
noncomputable def baseChangeEquiv :
    S ⊗[R] CatLib.BMWAlgebra R a z n ≃ₐ[S]
      CatLib.BMWAlgebra S (Units.map (algebraMap R S : R →* S) a)
        (Units.map (algebraMap R S : R →* S) z) n :=
  AlgEquiv.ofAlgHom (ofBaseChange a z n) (toBaseChange a z n)
    (ofBaseChange_comp_toBaseChange a z n) (toBaseChange_comp_ofBaseChange a z n)

end BaseChangeEquiv

section Basis

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (a z : Rˣ) (n : ℕ)

/-- The image of a basis of the Birman–Murakami–Wenzl algebra over `R` under the map induced by
a ring homomorphism `φ : R →+* S` is a basis of the algebra over `S` with the image
parameters. -/
theorem exists_basis_mapRingHom {ι : Type*} (b : Module.Basis ι R (CatLib.BMWAlgebra R a z n)) :
    ∃ b' : Module.Basis ι S
        (CatLib.BMWAlgebra S (Units.map (φ : R →* S) a) (Units.map (φ : R →* S) z) n),
      ∀ i, b' i = mapRingHom φ a z n (b i) := by
  let _ : Algebra R S := φ.toAlgebra
  refine ⟨(Algebra.TensorProduct.basis S b).map (baseChangeEquiv (S := S) a z n).toLinearEquiv,
    fun i => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  show ofBaseChange a z n ((1 : S) ⊗ₜ[R] b i) = _
  rw [ofBaseChange_tmul, one_smul]
  rfl

end Basis

section Generic

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] (a z : Rˣ) (n : ℕ)

/-- Generic freeness: over a Noetherian domain `R`, the Birman–Murakami–Wenzl algebra becomes a
free module after inverting one nonzero element of `R`. -/
theorem exists_free_localizationAway :
    ∃ r : R, r ≠ 0 ∧ Module.Free (Localization.Away r)
      (CatLib.BMWAlgebra (Localization.Away r)
        (Units.map (algebraMap R (Localization.Away r) : R →* Localization.Away r) a)
        (Units.map (algebraMap R (Localization.Away r) : R →* Localization.Away r) z) n) := by
  have hfin : Module.Finite R (CatLib.BMWAlgebra R a z n) := finite a z n
  have hfp : Module.FinitePresentation R (CatLib.BMWAlgebra R a z n) :=
    Module.finitePresentation_of_finite R _
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (nonZeroDivisors R) (LocalizedModule.mkLinearMap (nonZeroDivisors R) (CatLib.BMWAlgebra R a z n))
    (FractionRing R)
  refine ⟨r, nonZeroDivisors.ne_zero hr, ?_⟩
  exact Module.Free.of_equiv
    ((LocalizedModule.equivTensorProduct (Submonoid.powers r) (CatLib.BMWAlgebra R a z n)).trans
      (baseChangeEquiv (S := Localization.Away r) a z n).toLinearEquiv)

end Generic

section Dense

open Module

variable {K : Type u} [Field K] [CharZero K] {R : Type v} [CommRing R] [IsDomain R]
  [IsNoetherianRing R] [Algebra K R] (a z : Rˣ) (n N : ℕ)

/-- Let `R` be a Noetherian domain over a field `K` of characteristic zero, with parameters
`a z : Rˣ`. If the points `φ : R →ₐ[K] K` at which the Birman–Murakami–Wenzl algebra over `K`
with the parameters `φ a`, `φ z` is semisimple with a centre of dimension `N` are dense, that
is, every nonzero element of `R` is nonzero at one of them, then all points off the zeros of
one nonzero element of `R` are of this kind. -/
theorem exists_forall_isSemisimpleRing_and_finrank_center_of_dense
    (hdense : ∀ r : R, r ≠ 0 → ∃ φ : R →ₐ[K] K, φ r ≠ 0 ∧
      IsSemisimpleRing
        (CatLib.BMWAlgebra K (Units.map ((φ : R →+* K) : R →* K) a)
          (Units.map ((φ : R →+* K) : R →* K) z) n) ∧
      finrank K (Subalgebra.center K
        (CatLib.BMWAlgebra K (Units.map ((φ : R →+* K) : R →* K) a)
          (Units.map ((φ : R →+* K) : R →* K) z) n)) = N) :
    ∃ f : R, f ≠ 0 ∧ ∀ φ : R →ₐ[K] K, φ f ≠ 0 →
      IsSemisimpleRing
        (CatLib.BMWAlgebra K (Units.map ((φ : R →+* K) : R →* K) a)
          (Units.map ((φ : R →+* K) : R →* K) z) n) ∧
      finrank K (Subalgebra.center K
        (CatLib.BMWAlgebra K (Units.map ((φ : R →+* K) : R →* K) a)
          (Units.map ((φ : R →+* K) : R →* K) z) n)) = N := by
  classical
  obtain ⟨r, hr, hfree⟩ := exists_free_localizationAway a z n
  set a₁ : (Localization.Away r)ˣ :=
    Units.map (algebraMap R (Localization.Away r) : R →* Localization.Away r) a with ha₁
  set z₁ : (Localization.Away r)ˣ :=
    Units.map (algebraMap R (Localization.Away r) : R →* Localization.Away r) z with hz₁
  have hfin : Module.Finite (Localization.Away r) (CatLib.BMWAlgebra (Localization.Away r) a₁ z₁ n) :=
    finite a₁ z₁ n
  let b := Module.Free.chooseBasis (Localization.Away r) (CatLib.BMWAlgebra (Localization.Away r) a₁ z₁ n)
  -- points of `R` off the zeros of `r` are points of the localization
  have key : ∀ φ : R →ₐ[K] K, φ r ≠ 0 → ∃ φ' : Localization.Away r →ₐ[K] K,
      (∀ x, φ' (algebraMap R (Localization.Away r) x) = φ x) ∧
      Units.map ((φ' : Localization.Away r →+* K) : Localization.Away r →* K) a₁ =
        Units.map ((φ : R →+* K) : R →* K) a ∧
      Units.map ((φ' : Localization.Away r →+* K) : Localization.Away r →* K) z₁ =
        Units.map ((φ : R →+* K) : R →* K) z := by
    intro φ hφ
    have hu : IsUnit (φ r) := isUnit_iff_ne_zero.mpr hφ
    refine ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away r) r (f := φ) hu, ?_, ?_, ?_⟩
    · intro x
      exact IsLocalization.Away.lift_eq r hu x
    · ext
      exact IsLocalization.Away.lift_eq r hu _
    · ext
      exact IsLocalization.Away.lift_eq r hu _
  obtain ⟨φ₀, hφ₀r, hss, hN⟩ := hdense r hr
  obtain ⟨φ₀', hφ₀', ha₀, hz₀⟩ := key φ₀ hφ₀r
  rw [← ha₀, ← hz₀] at hss hN
  have := hss
  obtain ⟨e₀, he₀⟩ := exists_basis_mapRingHom (φ₀' : Localization.Away r →+* K) a₁ z₁ n b
  obtain ⟨f₁, hf₁, hall⟩ := CatLib.RegularTrace.exists_forall_isSemisimpleRing_and_finrank_center
    b φ₀' (mapRingHom (φ₀' : Localization.Away r →+* K) a₁ z₁ n) e₀
    ⟨fun r x => mapRingHom_smul _ _ _ _ r x, fun i => (he₀ i).symm⟩
  obtain ⟨j, x, hx⟩ := IsLocalization.Away.surj r f₁
  have hval : ∀ φ : R →ₐ[K] K, ∀ φ' : Localization.Away r →ₐ[K] K,
      (∀ y, φ' (algebraMap R (Localization.Away r) y) = φ y) → φ' f₁ * φ r ^ j = φ x := by
    intro φ φ' h
    rw [← h x, ← hx, map_mul, map_pow, h r]
  refine ⟨r * x, mul_ne_zero hr ?_, ?_⟩
  · intro hx0
    have := hval φ₀ φ₀' hφ₀'
    rw [hx0, map_zero] at this
    exact mul_ne_zero hf₁ (pow_ne_zero j hφ₀r) this
  · intro φ hφ
    rw [map_mul] at hφ
    have hφr : φ r ≠ 0 := left_ne_zero_of_mul hφ
    have hφx : φ x ≠ 0 := right_ne_zero_of_mul hφ
    obtain ⟨φ', hφ', ha', hz'⟩ := key φ hφr
    have hf' : φ' f₁ ≠ 0 := by
      intro h0
      have := hval φ φ' hφ'
      rw [h0, zero_mul] at this
      exact hφx this.symm
    obtain ⟨e, he⟩ := exists_basis_mapRingHom (φ' : Localization.Away r →+* K) a₁ z₁ n b
    have := hall φ' hf' _ (mapRingHom (φ' : Localization.Away r →+* K) a₁ z₁ n) e
      ⟨fun r x => mapRingHom_smul _ _ _ _ r x, fun i => (he i).symm⟩
    rw [hN] at this
    rw [← ha', ← hz']
    exact this

end Dense

section Laurent

open Module MvPolynomial

variable (K : Type u) [Field K] [CharZero K] (n N : ℕ)

/-- **Generic semisimplicity from a dense set of parameters.** Over a field `K` of
characteristic zero, suppose that the pairs of nonzero parameters at which the
Birman–Murakami–Wenzl algebra on `n` strands is semisimple with a centre of dimension `N` are
Zariski dense: every nonzero polynomial in two variables is nonzero at one of them. Then there is
a nonzero polynomial such that the algebra is semisimple with a centre of dimension `N` at all
pairs of nonzero parameters at which the polynomial does not vanish. -/
theorem exists_forall_isSemisimpleRing_and_finrank_center
    (hdense : ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 → ∃ l m : Kˣ,
      eval ![(l : K), (m : K)] p ≠ 0 ∧ IsSemisimpleRing (CatLib.BMWAlgebra K l m n) ∧
        finrank K (Subalgebra.center K (CatLib.BMWAlgebra K l m n)) = N) :
    ∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ ∀ l m : Kˣ, eval ![(l : K), (m : K)] f ≠ 0 →
      IsSemisimpleRing (CatLib.BMWAlgebra K l m n) ∧
        finrank K (Subalgebra.center K (CatLib.BMWAlgebra K l m n)) = N := by
  classical
  set t : MvPolynomial (Fin 2) K := X 0 * X 1 with ht
  have ht0 : t ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have hdom : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht0)
  have htu : IsUnit (algebraMap (MvPolynomial (Fin 2) K) (Localization.Away t) t) :=
    IsLocalization.Away.algebraMap_isUnit t
  have hXu : ∀ i : Fin 2,
      IsUnit (algebraMap (MvPolynomial (Fin 2) K) (Localization.Away t) (X i)) := by
    intro i
    rw [ht, map_mul] at htu
    fin_cases i
    · exact isUnit_of_mul_isUnit_left htu
    · exact isUnit_of_mul_isUnit_right htu
  set a : (Localization.Away t)ˣ := (hXu 0).unit with ha
  set z : (Localization.Away t)ˣ := (hXu 1).unit with hz
  -- the point of the localization given by a pair of nonzero parameters
  have key : ∀ l m : Kˣ, ∃ φ : Localization.Away t →ₐ[K] K,
      (∀ p, φ (algebraMap (MvPolynomial (Fin 2) K) (Localization.Away t) p) =
        eval ![(l : K), (m : K)] p) ∧
      Units.map ((φ : Localization.Away t →+* K) : Localization.Away t →* K) a = l ∧
      Units.map ((φ : Localization.Away t →+* K) : Localization.Away t →* K) z = m := by
    intro l m
    have hu : IsUnit (aeval ![(l : K), (m : K)] t) := by
      rw [ht, map_mul, aeval_X, aeval_X]
      simp
    refine ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away t) t
      (f := aeval ![(l : K), (m : K)]) hu, ?_, ?_, ?_⟩
    · intro p
      exact IsLocalization.Away.lift_eq t hu p
    · ext
      refine (IsLocalization.Away.lift_eq t hu _).trans ?_
      simp
    · ext
      refine (IsLocalization.Away.lift_eq t hu _).trans ?_
      simp
  -- clearing denominators
  have hclear : ∀ r : Localization.Away t, r ≠ 0 → ∃ p : MvPolynomial (Fin 2) K, p ≠ 0 ∧
      ∀ (l m : Kˣ) (φ : Localization.Away t →ₐ[K] K),
        (∀ p, φ (algebraMap (MvPolynomial (Fin 2) K) (Localization.Away t) p) =
          eval ![(l : K), (m : K)] p) → eval ![(l : K), (m : K)] p ≠ 0 → φ r ≠ 0 := by
    intro r hr
    obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj t r
    refine ⟨p, ?_, ?_⟩
    · rintro rfl
      rw [map_zero] at hp
      exact mul_ne_zero hr (pow_ne_zero k htu.ne_zero) hp
    · intro l m φ hφ hpe h0
      apply hpe
      rw [← hφ p, ← hp, map_mul, h0, zero_mul]
  obtain ⟨f, hf, hall⟩ := exists_forall_isSemisimpleRing_and_finrank_center_of_dense
    (K := K) a z n N (by
      intro r hr
      obtain ⟨p, hp, hpr⟩ := hclear r hr
      obtain ⟨l, m, hlm, hss, hN⟩ := hdense p hp
      obtain ⟨φ, hφ, hφa, hφz⟩ := key l m
      refine ⟨φ, hpr l m φ hφ hlm, ?_⟩
      rw [hφa, hφz]
      exact ⟨hss, hN⟩)
  obtain ⟨p, hp, hpf⟩ := hclear f hf
  refine ⟨p, hp, fun l m hlm => ?_⟩
  obtain ⟨φ, hφ, hφa, hφz⟩ := key l m
  have := hall φ (hpf l m φ hφ hlm)
  rw [hφa, hφz] at this
  exact this

end Laurent

section Classification

open Module MvPolynomial

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ)

/-- **Generic classification of the simple modules from a dense set of parameters.** Over an
algebraically closed field `K` of characteristic zero, suppose that the pairs of nonzero
parameters at which the Birman–Murakami–Wenzl algebra on `n` strands is semisimple, with a
centre whose dimension is the number of partitions of `n - 2 * k` for `k = 0, …, n / 2`, are
Zariski dense. Then there is a nonzero polynomial such that, at all pairs of nonzero parameters
at which it does not vanish, the algebra is semisimple and has a family of simple modules
indexed by these partitions that are pairwise non-isomorphic and exhaust the simple modules up to
isomorphism. -/
theorem generic_semisimple_classification_of_dense
    (hdense : ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 → ∃ l m : Kˣ,
      eval ![(l : K), (m : K)] p ≠ 0 ∧ IsSemisimpleRing (CatLib.BMWAlgebra K l m n) ∧
        finrank K (Subalgebra.center K (CatLib.BMWAlgebra K l m n)) =
          Fintype.card (Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k))) :
    ∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ ∀ l m : Kˣ, eval ![(l : K), (m : K)] f ≠ 0 →
      IsSemisimpleRing (CatLib.BMWAlgebra K l m n) ∧
      ∃ V : (Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k)) →
          ModuleCat.{u} (CatLib.BMWAlgebra K l m n),
        (∀ i, IsSimpleModule (CatLib.BMWAlgebra K l m n) (V i)) ∧
        (∀ i j, Nonempty (V i ≃ₗ[CatLib.BMWAlgebra K l m n] V j) → i = j) ∧
        ∀ (M : Type v) [AddCommGroup M] [Module (CatLib.BMWAlgebra K l m n) M],
          IsSimpleModule (CatLib.BMWAlgebra K l m n) M →
            ∃ i, Nonempty (M ≃ₗ[CatLib.BMWAlgebra K l m n] V i) := by
  obtain ⟨f, hf, hall⟩ := exists_forall_isSemisimpleRing_and_finrank_center K n _ hdense
  refine ⟨f, hf, fun l m hlm => ?_⟩
  obtain ⟨hss, hN⟩ := hall l m hlm
  have hfin : Module.Finite K (CatLib.BMWAlgebra K l m n) := finite l m n
  exact ⟨hss, CatLib.SimpleCount.exists_simple_family K _ hN.symm⟩

end Classification

end CatLib.BMWAlgebra
