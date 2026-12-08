module

public import CatLib.FusionCategory.Dimension.FrobeniusPerron
public import CatLib.TensorCategory.Prerequisites
public import CatLib.FusionCategory.Grothendieck.Grothendieck
public import CatLib.FusionCategory.Grothendieck.FusionRules
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.CategoryTheory.Balanced

/-! # Projective covers, regular objects and integrals

In Chapter 6, a multiplication matrix counts composition factors. Formula (1.7)
computes these multiplicities using maps *from projective covers*. This also
applies to categories which are not semisimple. The family of covers is an
explicit input; `SimpleProjectiveCovers.fpDim_congr` handles changes of this family.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical

namespace CatLib

universe w v u

section Projectives

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- Proposition 4.2.12. For a projective object `P`, tensoring by `X` on the
left preserves projectivity, since its right adjoint preserves epimorphisms. -/
theorem projective_tensor_left (X P : C) [hP : Projective P] : Projective (X ⊗ P) := by
  let := (tensorLeftAdjunction (ᘁ(ᘁX)) (ᘁX)).isLeftAdjoint
  exact (tensorLeftAdjunction (ᘁX) X).map_projective P hP

/-- Proposition 4.2.12 also holds for tensoring a projective object `P` by `X` on the right. -/
theorem projective_tensor_right (P X : C) [hP : Projective P] : Projective (P ⊗ X) := by
  let := (tensorRightAdjunction Xᘁ (Xᘁ)ᘁ).isLeftAdjoint
  exact (tensorRightAdjunction X Xᘁ).map_projective P hP

/-- Proposition 6.1.3, dual projectivity. The triangle identity exhibits `Pᘁ`
as a retract of `(Pᘁ ⊗ P) ⊗ Pᘁ`, which is projective by tensor stability. -/
theorem projective_dual (P : C) [Projective P] : Projective Pᘁ := by
  have := projective_tensor_left Pᘁ P
  have := projective_tensor_right (Pᘁ ⊗ P) Pᘁ
  let r : Retract Pᘁ ((Pᘁ ⊗ P) ⊗ Pᘁ) :=
    { i := (ρ_ Pᘁ).inv ≫ Pᘁ ◁ η_ P Pᘁ ≫ (α_ _ _ _).inv
      r := ε_ P Pᘁ ▷ Pᘁ ≫ (λ_ Pᘁ).hom
      retract := by simp }
  exact r.projective

end Projectives

section Injectivity

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C]

/-- If `P` is projective, then tensoring a mono `f` by `P` makes it split:
tensor the cokernel short exact sequence and split off its projective quotient. -/
def tensorLeftSplitMono (P : C) [Projective P] {X Y : C} (f : X ⟶ Y) [mf : Mono f] :
    SplitMono ((tensorLeft P).map f) := by
  let S := ShortComplex.cokernelSequence f
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f) mf
    inferInstance
  have : Projective (S.map (tensorLeft P)).X₃ := projective_tensor_right P S.X₃
  let s := (tensorLeft_shortExact P hS).splittingOfProjective
  exact ⟨s.r, s.f_r⟩

/-- Proposition 6.1.3. A projective object `P` is injective. Under the duality
adjunction, extending a map into `P ⊗ 𝟙` amounts to extending it across a
split monomorphism obtained by tensoring with the projective dual. -/
theorem injective_of_projective (P : C) [Projective P] : Injective P := by
  have := projective_dual P
  let adj := tensorLeftAdjunction P Pᘁ
  apply Injective.of_iso (ρ_ P)
  constructor
  intro X Y g f mf
  let s := tensorLeftSplitMono Pᘁ f
  let u := (adj.homEquiv X (𝟙_ C)).symm g
  refine ⟨adj.homEquiv Y (𝟙_ C) (s.retraction ≫ u), ?_⟩
  rw [← adj.homEquiv_naturality_left, ← Category.assoc, s.id, Category.id_comp]
  exact Equiv.apply_symm_apply _ _

end Injectivity

section Covers

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (k : Type w) [Field k] [Linear k C]

/-- An epi endomorphism `f` in a Hom-finite category is invertible. Precomposition
by `f` is an injective endomorphism of a finite-dimensional vector space. -/
theorem isIso_of_epi_end [LocallyFinite k C] {X : C} (f : X ⟶ X) [Epi f] : IsIso f := by
  let L := Linear.leftComp k X f
  have h : Function.Injective L := fun _ _ eq ↦ (cancel_epi f).1 eq
  obtain ⟨g, hg⟩ := L.surjective_of_injective h (𝟙 X)
  have : IsSplitMono f := IsSplitMono.mk' ⟨g, hg⟩
  exact isIso_of_epi_of_isSplitMono f

/-- Projective covers `p` and `q` of the same object have isomorphic sources.
Epimorphisms between the sources in both directions have an invertible composite. -/
theorem IsProjectiveCover.nonempty_iso [LocallyFinite k C] {X P Q : C} {p : P ⟶ X} {q : Q ⟶ X}
    (hp : IsProjectiveCover p) (hq : IsProjectiveCover q) : Nonempty (P ≅ Q) := by
  obtain ⟨a, ha, _⟩ := hq.factors p hp.projective hp.epi
  obtain ⟨b, hb, _⟩ := hp.factors q hq.projective hq.epi
  have := isIso_of_epi_end k (a ≫ b)
  have : Mono a := mono_of_mono a b
  have := isIso_of_mono_of_epi a
  exact ⟨asIso a⟩

/-- A family of projective covers of all simple representatives of `C`.
The arrow and its minimality property are retained so later proofs can use them. -/
structure SimpleProjectiveCovers (C : Type u) [Category.{v} C] [Abelian C] where
  /-- `obj i` is the chosen projective covering the simple class `i`. -/
  obj : SimpleClass C → C
  /-- The quotient onto the chosen representative of `i`. -/
  π (i : SimpleClass C) : obj i ⟶ i.rep
  /-- The arrow to `i.rep` has the universal minimality property of a projective cover. -/
  isCover (i : SimpleClass C) : IsProjectiveCover (π i)

/-- Choose a projective cover for every simple class in the finite category `C`
over `k`, using exactly the existence assertion in Definition 1.8.6. -/
def SimpleProjectiveCovers.choose (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C] : SimpleProjectiveCovers C := by
  have h (i : SimpleClass C) := FiniteAbelianCategory.exists_cover (k := k) i.rep
  exact { obj := fun i ↦ (h i).choose
          π := fun i ↦ (h i).choose_spec.choose
          isCover := fun i ↦ (h i).choose_spec.choose_spec }

/-- The source of every cover in the family `P` is projective. -/
instance SimpleProjectiveCovers.projective (P : SimpleProjectiveCovers C) (i : SimpleClass C) :
    Projective (P.obj i) := (P.isCover i).projective

/-- Formula (1.7). Over an algebraically closed field, the multiplicity of the
simple class `i` in `X` is the dimension of the maps from its projective cover. -/
def SimpleProjectiveCovers.multiplicity (P : SimpleProjectiveCovers C) (i : SimpleClass C) (X : C) :
    ℕ := Module.finrank k (P.obj i ⟶ X)

/-- The cover formula is invariant under different choices `P,Q` and isomorphisms of `X,Y`. -/
theorem SimpleProjectiveCovers.multiplicity_congr [LocallyFinite k C] (P Q : SimpleProjectiveCovers C)
    (i : SimpleClass C) {X Y : C} (e : X ≅ Y) :
    P.multiplicity k i X = Q.multiplicity k i Y := by
  obtain ⟨a⟩ := (P.isCover i).nonempty_iso k (Q.isCover i)
  exact (Linear.homCongr k a e).finrank_eq

/-- The Cartan matrix of §1.8.14 in the row convention of §6.6.
Entry `(i,j)` counts the simple `j` in the projective cover of `i`. -/
def SimpleProjectiveCovers.cartan (P : SimpleProjectiveCovers C) :
    Matrix (SimpleClass C) (SimpleClass C) ℕ := fun i j ↦ P.multiplicity k j (P.obj i)

variable [MonoidalCategory C]

/-- Left multiplication by `X` on the simple basis of the Grothendieck group.
Column `j` records all composition multiplicities of `X ⊗ j.rep` via (1.7). -/
def SimpleProjectiveCovers.tensorMatrix (P : SimpleProjectiveCovers C) (X : C) :
    Matrix (SimpleClass C) (SimpleClass C) ℕ := fun i j ↦ P.multiplicity k i (X ⊗ j.rep)

variable [FiniteAbelianCategory k C]

/-- FP dimension for a finite tensor category, including the nonsemisimple
case: the spectral radius of left multiplication by the class of the actual object `X`. -/
def SimpleProjectiveCovers.fpDim [IsAlgClosed k] (P : SimpleProjectiveCovers C) (X : C) : ℝ := by
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  letI := Fintype.ofFinite (SimpleClass C)
  exact (spectralRadius ℂ ((P.tensorMatrix k X).map (Nat.castRingHom ℂ))).toReal

variable [IsAlgClosed k]

/-- FP dimension does not depend on the chosen covers or the representative of `X`. -/
theorem SimpleProjectiveCovers.fpDim_congr (P Q : SimpleProjectiveCovers C)
    {X Y : C} (e : X ≅ Y) : P.fpDim k X = Q.fpDim k Y := by
  have h : P.tensorMatrix k X = Q.tensorMatrix k Y :=
    funext fun i ↦ funext fun j ↦ P.multiplicity_congr k Q i (e ⊗ᵢ Iso.refl j.rep)
  simp [fpDim, h]

/-- The regular virtual projective object (§6.1.6), in complex coordinates indexed by the
projective covers. The coordinate of `P.obj i` is the FP dimension of the simple `i.rep`. -/
def SimpleProjectiveCovers.regularObject (P : SimpleProjectiveCovers C) : SimpleClass C → ℂ :=
  fun i ↦ P.fpDim k i.rep

/-- The FP dimension of the finite tensor category (§6.1.7) weights each
simple dimension by the dimension of its projective cover. -/
def SimpleProjectiveCovers.categoryFPDim (P : SimpleProjectiveCovers C) : ℝ := by
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  letI := Fintype.ofFinite (SimpleClass C)
  exact ∑ i : SimpleClass C, P.fpDim k i.rep * P.fpDim k (P.obj i)

/-- Replacing all projective covers leaves the category dimension unchanged. -/
theorem SimpleProjectiveCovers.categoryFPDim_eq (P Q : SimpleProjectiveCovers C) :
    P.categoryFPDim k = Q.categoryFPDim k := by
  unfold categoryFPDim
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨e⟩ := (P.isCover i).nonempty_iso k (Q.isCover i)
  rw [P.fpDim_congr k Q (Iso.refl i.rep), P.fpDim_congr k Q e]

/-- Definition 6.1.13. The finite tensor category is integral when every
simple basis element has integer FP dimension. -/
def SimpleProjectiveCovers.IsIntegral (P : SimpleProjectiveCovers C) : Prop :=
  ∀ i : SimpleClass C, ∃ n : ℕ, P.fpDim k i.rep = n

/-- The dimension function on objects of a finite tensor category, evaluated with
the covers supplied by Definition 1.8.6. Any family gives the same value. -/
def finiteTensorFPDim (X : C) : ℝ := (SimpleProjectiveCovers.choose k C).fpDim k X

/-- The FP dimension of the whole finite tensor category, including the contribution
of the radical of each projective cover in the nonsemisimple case. -/
def finiteTensorGlobalFPDim : ℝ := (SimpleProjectiveCovers.choose k C).categoryFPDim k

variable [RigidCategory C]

/-- Definition 6.4.4. The dual of a projective cover of the unit is a projective
cover of the distinguished simple object `D`. Here `Pᘁ` is EGNO's `P*`. -/
def IsDistinguishedObject (D : C) : Prop :=
  Simple D ∧ ∃ (P : C) (p : P ⟶ 𝟙_ C) (q : Pᘁ ⟶ D), IsProjectiveCover p ∧ IsProjectiveCover q

/-- Definition 6.5.7. The tensor unit itself represents the distinguished
isomorphism class. -/
def IsUnimodularCategory (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [RigidCategory C] : Prop := IsDistinguishedObject (𝟙_ C)

end Covers

/-- The Frobenius–Perron dimension of an object in a finite tensor category over an
algebraically closed field, computed from its projective-cover multiplicities. -/
abbrev FiniteTensorCategory.fpDim (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C] (X : C) : ℝ :=
  finiteTensorFPDim k X

/-- The global Frobenius–Perron dimension of a finite tensor category. Each simple
contributes its dimension times the dimension of its projective cover (EGNO 6.1.7). -/
abbrev FiniteTensorCategory.globalFPDim (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [FiniteTensorCategory k C] : ℝ :=
  finiteTensorGlobalFPDim (C := C) k

section Semisimple

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Any epimorphism from a finite sum of simples onto a simple object splits.
At least one component is nonzero, so Schur's lemma gives a section. -/
theorem IsFiniteSemisimple.isSplitEpi {P X : C} (hP : IsFiniteSemisimple P) [Simple X]
    (p : P ⟶ X) [Epi p] : IsSplitEpi p := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := hP
  let f := e.inv ≫ p
  have nz : ∃ i, biproduct.ι V i ≫ f ≠ 0 := by
    by_contra! h
    have z : f = 0 := biproduct.hom_ext' _ _ (fun i ↦ by simpa using h i)
    apply id_nonzero X
    apply (cancel_epi (e.inv ≫ p)).1
    simpa [f] using z
  let i := nz.choose
  let := hV i
  let g := biproduct.ι V i ≫ f
  have : IsIso g := isIso_of_hom_simple nz.choose_spec
  refine IsSplitEpi.mk' ⟨inv g ≫ biproduct.ι V i ≫ e.inv, ?_⟩
  simp [g, f, Category.assoc]

end Semisimple

section Multifusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MultifusionCategory k C]

include k in
/-- A simple `X` in a multifusion category is a retract of its projective cover,
because that cover is semisimple. Thus `X` itself is projective. -/
theorem MultifusionCategory.projective_simple (X : C) [Simple X] : Projective X := by
  obtain ⟨P, p, hp⟩ := FiniteAbelianCategory.exists_cover (k := k) X
  have := hp.projective
  have := hp.epi
  have := (IsMultifusionCategory.semisimple (k := k) P).isSplitEpi p
  exact (⟨section_ p, p, by simp⟩ : Retract X P).projective

/-- In a multifusion category the identity of each simple is its own projective cover. -/
def MultifusionCategory.simpleCovers : SimpleProjectiveCovers C where
  obj i := i.rep
  π _ := 𝟙 _
  isCover i := ⟨projective_simple k i.rep, inferInstance, fun q _ epi ↦ ⟨q, epi, by simp⟩⟩

end Multifusion

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [FusionCategory k C]

/-- Every simple object of a fusion category is projective. -/
theorem FusionCategory.projective_simple (X : C) [Simple X] : Projective X :=
  MultifusionCategory.projective_simple k X

/-- The identity covers of the simple objects in a fusion category. -/
abbrev FusionCategory.simpleCovers : SimpleProjectiveCovers C :=
  MultifusionCategory.simpleCovers k

include k in
/-- Remark 6.5.9. In a fusion category the unit is simple and projective,
and its dual is isomorphic to itself. These give both covers defining unimodularity. -/
theorem FusionCategory.isUnimodular : IsUnimodularCategory C := by
  have := simpleUnit (C := C) k
  have hP := projective_simple k (𝟙_ C)
  let : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual _
  let e : (𝟙_ C)ᘁ ≅ 𝟙_ C :=
    rightDualIso (inferInstance : ExactPairing (𝟙_ C) (𝟙_ C)ᘁ) (exactPairingUnit (C := C))
  refine ⟨inferInstance, 𝟙_ C, 𝟙 _, e.hom, ?_, ?_⟩
  · exact ⟨hP, inferInstance, fun q _ epi ↦ ⟨q, epi, by simp⟩⟩
  · exact ⟨Projective.of_iso e.symm hP, inferInstance,
      fun q _ _ ↦ ⟨q ≫ e.inv, inferInstance, by simp⟩⟩

variable [IsAlgClosed k]

/-- For a fusion category the general projective-cover FP dimension agrees with
the fusion-matrix dimension. With identity covers, the matrices coincide. -/
theorem finiteTensorFPDim_eq_fusionFPDim (X : C) :
    FiniteTensorCategory.fpDim k X = FusionCategory.fpDim k X := by
  change finiteTensorFPDim k X = fusionFPDim k X
  unfold finiteTensorFPDim
  rw [SimpleProjectiveCovers.fpDim_congr k _ (FusionCategory.simpleCovers (C := C) k) (Iso.refl X)]
  rfl

/-- Remark 6.1.8. In a fusion category the projective-weighted dimension is
the sum of the squares of the simple FP dimensions. -/
theorem finiteTensorGlobalFPDim_eq_fusionGlobalFPDim :
    FiniteTensorCategory.globalFPDim k C = FusionCategory.globalFPDim k C := by
  change finiteTensorGlobalFPDim (C := C) k = fusionGlobalFPDim (C := C) k
  unfold finiteTensorGlobalFPDim
  rw [SimpleProjectiveCovers.categoryFPDim_eq k _ (FusionCategory.simpleCovers (C := C) k)]
  simp only [SimpleProjectiveCovers.categoryFPDim, fusionGlobalFPDim, pow_two]
  rfl

end Fusion

section Integrals

variable {k H : Type*} [Field k] [Ring H] [Algebra k H]

/-- Left integrals in an augmented algebra `(H, ε)` (§6.5.1) are the vectors
on which left multiplication by every `x` acts by the scalar `ε x`. -/
def leftIntegrals (ε : H →ₐ[k] k) : Submodule k H where
  carrier := {t | ∀ x, x * t = ε x • t}
  zero_mem' _ := by simp
  add_mem' ha hb x := by simp [mul_add, smul_add, ha x, hb x]
  smul_mem' r _ ht x := by simp [ht x, smul_comm r (ε x)]

/-- Right integrals in `(H, ε)` satisfy the corresponding scalar rule for right multiplication. -/
def rightIntegrals (ε : H →ₐ[k] k) : Submodule k H where
  carrier := {t | ∀ x, t * x = ε x • t}
  zero_mem' _ := by simp
  add_mem' ha hb x := by simp [add_mul, smul_add, ha x, hb x]
  smul_mem' r _ ht x := by simp [ht x, smul_comm r (ε x)]

/-- Right multiplication by any `y` preserves the space of left integrals (§6.5). -/
theorem mul_mem_leftIntegrals (ε : H →ₐ[k] k) {t : H} (ht : t ∈ leftIntegrals ε) (y : H) :
    t * y ∈ leftIntegrals ε := fun x ↦ by rw [← mul_assoc, ht x, smul_mul_assoc]

/-- For a nonzero left integral `t`, the square is nonzero exactly when its counit is nonzero
(the equivalence (ii)–(iii) of Proposition 6.5.6). -/
theorem integral_sq_ne_zero_iff (ε : H →ₐ[k] k) {t : H} (ht : t ∈ leftIntegrals ε) (h : t ≠ 0) :
    t ^ 2 ≠ 0 ↔ ε t ≠ 0 := by simp [pow_two, ht t, h]

/-- Dividing a left integral `t` by its nonzero counit gives an idempotent (6.5.6). -/
theorem normalized_integral_idempotent (ε : H →ₐ[k] k) {t : H} (ht : t ∈ leftIntegrals ε)
    (h : ε t ≠ 0) : IsIdempotentElem ((ε t)⁻¹ • t) := by
  change _ * _ = _
  simp [ht t, ← smul_assoc, h]

/-- A finite-dimensional quasi-Hopf algebra is unimodular precisely when these subspaces
for its counit `ε` agree (§6.5.7). -/
def HasCoincidentIntegrals (ε : H →ₐ[k] k) : Prop := leftIntegrals ε = rightIntegrals ε

end Integrals

end CatLib
