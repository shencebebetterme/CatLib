/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, TemperleyLieb/Algebra, Lemmas/TemperleyLieb/GeneratorDiagram, Lemmas/TemperleyLieb/TLBasic.
-/
module

public import CatLib.TemperleyLieb.Category
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import CatLib.TemperleyLieb.CupCap
public import CatLib.TemperleyLieb.Relations

@[expose] public section

/-
The diagram basis of the Temperley–Lieb algebra, the coefficient of the identity diagram, the
generators, and the map that adds a strand.
-/

open CategoryTheory

namespace CatLib.TemperleyLieb

namespace TL

universe u

variable (k : Type u) [CommRing k] (δ : k)

/-- Read a Temperley–Lieb endomorphism as its finite diagram expansion. -/
noncomputable def toDiagrams (n : ℕ) : TL k δ n ≃ₗ[k] (Diagram n n →₀ k) where
  toFun := End.asHom (X := TLCat.obj k δ n)
  invFun := End.of (X := TLCat.obj k δ n)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The basis of the Temperley–Lieb algebra on `n` strands given by the diagrams: the basis
vector of a diagram `D` is the combination in which `D` has coefficient `1` and every other
diagram has coefficient `0`.

See more: costantino-le-stated-skein p.26 -/
noncomputable def basis (n : ℕ) : Module.Basis (Diagram n n) k (TL k δ n) :=
  Finsupp.basisSingleOne.map (toDiagrams k δ n).symm

/-- The linear functional on the Temperley–Lieb algebra that is dual to the identity diagram
with respect to the diagram basis: the coefficient of the identity diagram.

See more: costantino-le-stated-skein p.26 -/
noncomputable def eps (n : ℕ) : TL k δ n →ₗ[k] k :=
  (basis k δ n).coord (Diagram.id n)

/-- The generator of the Temperley–Lieb algebra on `n` strands that joins the strands `i` and
`i + 1`, for `i + 1 < n`: the basis vector of the diagram with an arc between the bottom points
`i`, `i + 1`, an arc between the top points `i`, `i + 1`, and vertical strands elsewhere.

See more: kuperberg-spiders p.6
See more: ridout-saint-aubin-temperley-lieb p.5
Convention: strands are numbered from `0`, so `gen k δ i h` is the generator with index `i + 1` of the sources. -/
noncomputable def gen {n : ℕ} (i : ℕ) (h : i + 1 < n) : TL k δ n :=
  basis k δ n (Diagram.cupCap i h)

/-- The linear map from the Temperley–Lieb algebra on `n` strands to that on `n + 1` strands
that adds one vertical strand to the right of every diagram, so that the new strand is the last
one, with index `n`. -/
noncomputable def addStrand (n : ℕ) : TL k δ n →ₗ[k] TL k δ (n + 1) :=
  (toDiagrams k δ (n + 1)).symm.toLinearMap.comp
    (((tensorLin (k := k)).flip (Finsupp.single (Diagram.id 1) 1)).comp
      (toDiagrams k δ n).toLinearMap)

end TL

end CatLib.TemperleyLieb

/-
Diagram-level facts about the generators of the Temperley–Lieb algebras: reflection, adding a
strand, absorption by a diagram with an arc at the same place, the identity diagram as the only
diagram without arcs on one side, and the induction principle saying that every diagram is a
product of generators.
-/

namespace CatLib.TemperleyLieb

open Sum

/-- The reflection of a generator pairing is the same pairing. -/
theorem flipPartner_cupCapPartner {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    flipPartner (cupCapPartner i h) = cupCapPartner i h := by
  funext w
  rcases w with j | j <;> simp only [flipPartner, Sum.swap_inl, Sum.swap_inr, cupCapPartner] <;>
    split_ifs <;> rfl

/-- A generator pairing with one more strand on the right is the generator pairing at the same
place on one more strand. -/
theorem tensorPartner_cupCapPartner_idPartner {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    tensorPartner (cupCapPartner i h) (idPartner 1) =
      cupCapPartner i (Nat.lt_succ_of_lt h) := by
  funext w
  obtain ⟨w, rfl⟩ := (tensorEquiv n n 1 1).surjective w
  rw [tensorPartner_apply]
  rcases w with (j | j) | (j | j)
  · simp only [Sum.map_inl, tensorEquiv_inl_inl, cupCapPartner, Fin.val_castAdd]
    split_ifs <;> simp only [tensorEquiv_inl_inl, tensorEquiv_inl_inr] <;> rfl
  · simp only [Sum.map_inl, tensorEquiv_inl_inr, cupCapPartner, Fin.val_castAdd]
    split_ifs <;> simp only [tensorEquiv_inl_inl, tensorEquiv_inl_inr] <;> rfl
  · have h1 : ((Fin.natAdd n j : Fin (n + 1)) : ℕ) ≠ i := by simp only [Fin.val_natAdd]; omega
    have h2 : ((Fin.natAdd n j : Fin (n + 1)) : ℕ) ≠ i + 1 := by
      simp only [Fin.val_natAdd]; omega
    simp only [Sum.map_inr, tensorEquiv_inr_inl, cupCapPartner, ite_eq_right h1, ite_eq_right h2]
    rfl
  · have h1 : ((Fin.natAdd n j : Fin (n + 1)) : ℕ) ≠ i := by simp only [Fin.val_natAdd]; omega
    have h2 : ((Fin.natAdd n j : Fin (n + 1)) : ℕ) ≠ i + 1 := by
      simp only [Fin.val_natAdd]; omega
    simp only [Sum.map_inr, tensorEquiv_inr_inr, cupCapPartner, ite_eq_right h1, ite_eq_right h2]
    rfl

namespace Diagram

variable {n : ℕ}

/-- The diagram of a generator is its own reflection. -/
theorem flip_cupCap (i : ℕ) (h : i + 1 < n) : (cupCap i h).flip = cupCap i h :=
  Subtype.ext (flipPartner_cupCapPartner i h)

/-- The diagram of a generator with one more strand on the right is the diagram of the generator
at the same place on one more strand. -/
theorem cupCap_tensor_id (i : ℕ) (h : i + 1 < n) :
    (cupCap i h).tensor (Diagram.id 1) = cupCap i (Nat.lt_succ_of_lt h) :=
  Subtype.ext (tensorPartner_cupCapPartner_idPartner i h)

/-- A diagram with an arc joining the top points `i` and `i + 1` absorbs the generator diagram
stacked above it: the result is the same diagram. -/
theorem comp_cupCap_of_top_arc (i : ℕ) (h : i + 1 < n) {l : ℕ} (D : Diagram l n)
    (hD : D.1 (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩) :
    D.comp (cupCap i h) = D :=
  Subtype.ext (stack_cupCap D.isPairing (isPairing_cupCapPartner i h)
    (isCupCapAt_cupCapPartner i h) fun _ => hD).2

/-- A diagram with an arc joining the top points `i` and `i + 1` absorbs the generator diagram
stacked above it: one closed loop appears. -/
theorem loops_cupCap_of_top_arc (i : ℕ) (h : i + 1 < n) {l : ℕ} (D : Diagram l n)
    (hD : D.1 (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩) :
    D.loops (cupCap i h) = 1 :=
  (stack_cupCap D.isPairing (isPairing_cupCapPartner i h)
    (isCupCapAt_cupCapPartner i h) fun _ => hD).1

/-- A diagram with an arc joining the bottom points `i` and `i + 1` absorbs the generator
diagram stacked below it: the result is the same diagram. -/
theorem cupCap_comp_of_bottom_arc (i : ℕ) (h : i + 1 < n) {l : ℕ} (D : Diagram n l)
    (hD : D.1 (inl ⟨i, Nat.lt_of_succ_lt h⟩) = inl ⟨i + 1, h⟩) :
    (cupCap i h).comp D = D :=
  Subtype.ext (cupCap_stack D.isPairing (isPairing_cupCapPartner i h)
    (isCupCapAt_cupCapPartner i h) fun _ => hD).2

/-- A diagram with an arc joining the bottom points `i` and `i + 1` absorbs the generator
diagram stacked below it: one closed loop appears. -/
theorem cupCap_loops_of_bottom_arc (i : ℕ) (h : i + 1 < n) {l : ℕ} (D : Diagram n l)
    (hD : D.1 (inl ⟨i, Nat.lt_of_succ_lt h⟩) = inl ⟨i + 1, h⟩) :
    (cupCap i h).loops D = 1 :=
  (cupCap_stack D.isPairing (isPairing_cupCapPartner i h)
    (isCupCapAt_cupCapPartner i h) fun _ => hD).1

/-- If a stack of two diagrams is the identity diagram, then both are. -/
theorem eq_id_of_comp_eq_id {a b : Diagram n n} (h : a.comp b = Diagram.id n) :
    a = Diagram.id n ∧ b = Diagram.id n := by
  have ha : a = Diagram.id n := by
    apply Diagram.ext
    apply a.2.eq_idPartner
    intro x x' hx
    have h1 := stack_inl_of_inl a.1 b.1 hx
    have h2 : (stack a.1 b.1).1 = idPartner n := congrArg Subtype.val h
    rw [h2] at h1
    cases h1
  refine ⟨ha, ?_⟩
  rw [ha, id_comp] at h
  exact h

/-- A diagram other than the identity has an arc joining two neighbouring top points. -/
theorem exists_inr_succ_of_ne_id {a : Diagram n n} (h : a ≠ Diagram.id n) :
    ∃ (i : ℕ) (hi : i + 1 < n), a.1 (inr ⟨i, by omega⟩) = inr ⟨i + 1, hi⟩ := by
  have key : ∃ b b', a.1 (inr b) = inr b' := by
    by_contra hcon
    apply h
    have hf : a.flip = Diagram.id n := by
      apply Diagram.ext
      apply a.flip.2.eq_idPartner
      intro x x' hx
      apply hcon
      refine ⟨x, x', ?_⟩
      have := congrArg Sum.swap hx
      simpa [Diagram.flip, flipPartner] using this
    rw [← flip_flip a, hf, flip_id]
  obtain ⟨b, b', hb⟩ := key
  exact a.2.exists_inr_succ hb

/-- A diagram whose pairing is a cup–cap pairing at `i` is the generator diagram at `i`. -/
theorem eq_cupCap_of_isCupCapAt {g : Diagram n n} {i : ℕ} (hi : i + 1 < n)
    (h : IsCupCapAt g.1 i) : g = cupCap i hi :=
  Diagram.ext (IsCupCapAt.eq g.isPairing (isPairing_cupCapPartner i hi) h
    (isCupCapAt_cupCapPartner i hi))

/-- A generator diagram is not the identity diagram. -/
theorem cupCap_ne_id (i : ℕ) (hi : i + 1 < n) : cupCap i hi ≠ Diagram.id n := by
  intro h
  have h1 : (cupCap i hi).1 (inl ⟨i, by omega⟩) = inl ⟨i + 1, hi⟩ := cupCapPartner_inl_left i hi
  rw [h] at h1
  cases h1

/-- Adding a strand to the right of a diagram gives the identity diagram only from the identity
diagram. -/
theorem tensor_id_eq_id_iff {a : Diagram n n} :
    a.tensor (Diagram.id 1) = Diagram.id (n + 1) ↔ a = Diagram.id n := by
  constructor
  · intro h
    apply Diagram.ext
    have h1 : tensorPartner a.1 (idPartner 1) = tensorPartner (idPartner n) (idPartner 1) := by
      rw [tensorPartner_idPartner]
      exact congrArg Subtype.val h
    funext w
    have h2 := congrFun h1 (tensorEquiv n n 1 1 (inl w))
    rw [tensorPartner_apply, tensorPartner_apply, Sum.map_inl, Sum.map_inl] at h2
    exact Sum.inl_injective ((tensorEquiv n n 1 1).injective h2)
  · rintro rfl
    exact Diagram.ext (tensorPartner_idPartner n 1)

/-- **Every diagram on `n` strands is a product of generators** (Ridout–Saint-Aubin,
Lemma 2.1), as an induction principle: a property of diagrams on `n` strands that holds for the
identity diagram, and passes from a diagram to the diagram with a generator on top whenever no
loop is closed, holds for every diagram. -/
theorem induction_cupCap {P : Diagram n n → Prop} (hid : P (Diagram.id n))
    (hstep : ∀ (d : Diagram n n) (i : ℕ) (hi : i + 1 < n), P d → d.loops (cupCap i hi) = 0 →
      P (d.comp (cupCap i hi))) (d : Diagram n n) : P d := by
  have key : ∀ hf : IsDiagram d.1, P ⟨d.1, hf⟩ := by
    refine induction_cupCapPartner (P := fun f => ∀ hf : IsDiagram f, P ⟨f, hf⟩) ?_ ?_ d.2
    · intro _
      exact hid
    · intro f i hi hf ih hloop _
      exact hstep ⟨f, hf⟩ i hi (ih hf) hloop
  exact key d.2

end Diagram

end CatLib.TemperleyLieb

/-
Basic calculus in the Temperley–Lieb algebras: products of basis diagrams, the coefficient of
the identity diagram, reflection as an anti-automorphism, adding a strand as an algebra map, and
the absorption of a generator by a diagram that has an arc at the same place.
-/

namespace CatLib.TemperleyLieb

open Sum

namespace TL

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The product of the Temperley–Lieb algebra is composition, with the left factor on top. -/
theorem mul_def (x y : TL k δ n) : x * y = End.of (compose δ y.asHom x.asHom) :=
  rfl

/-- The unit of the Temperley–Lieb algebra is the identity diagram. -/
theorem one_def : (1 : TL k δ n) = End.of (Finsupp.single (Diagram.id n) 1) :=
  rfl

/-- A basis vector is the combination with coefficient one on its diagram. -/
theorem basis_apply (D : Diagram n n) : basis k δ n D = End.of (Finsupp.single D 1) := by
  rw [basis, Module.Basis.map_apply, Finsupp.coe_basisSingleOne]; rfl

/-- The basis vector of the identity diagram is the unit. -/
theorem basis_id : basis k δ n (Diagram.id n) = 1 :=
  basis_apply _

/-- The product of two basis diagrams: the left one is stacked on the right one and each closed
loop gives a factor `δ`. -/
theorem basis_mul_basis (a b : Diagram n n) :
    basis k δ n a * basis k δ n b = δ ^ b.loops a • basis k δ n (b.comp a) := by
  rw [basis_apply, basis_apply, basis_apply]
  apply End.ext
  show compose δ (Finsupp.single b (1 : k)) (Finsupp.single a 1) =
    δ ^ b.loops a • (Finsupp.single (b.comp a) (1 : k) : Diagram n n →₀ k)
  rw [compose_single_single]
  simp

/-- The coefficient of the identity diagram in a basis vector. -/
theorem eps_basis (D : Diagram n n) :
    eps k δ n (basis k δ n D) = if D = Diagram.id n then 1 else 0 := by
  classical
  rw [eps, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- The coefficient of the identity diagram in the unit is one. -/
theorem eps_one : eps k δ n 1 = 1 := by
  rw [← basis_id, eps_basis, ite_eq_left rfl]

/-- Every element is a combination of basis diagrams: induction principle. -/
theorem induction_on {P : TL k δ n → Prop} (x : TL k δ n) (zero : P 0)
    (basis : ∀ D, P (basis k δ n D)) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : k) x, P x → P (r • x)) : P x := by
  have hx : x ∈ Submodule.span k (Set.range (TL.basis k δ n)) := by
    rw [(TL.basis k δ n).span_eq]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, rfl⟩ := hy
    exact basis D
  | zero => exact zero
  | add y z _ _ hy hz => exact add y z hy hz
  | smul r y _ hy => exact smul r y hy

/-- Reflection of diagrams in a horizontal line, as a linear automorphism of the
Temperley–Lieb algebra. -/
noncomputable def flip : TL k δ n ≃ₗ[k] TL k δ n :=
  (toDiagrams k δ n).trans ((LinearEquiv.ofInvolutive
    (flipLin (k := k) (m := n) (n := n)) flipLin_flipLin).trans (toDiagrams k δ n).symm)

/-- Reflection sends the basis vector of a diagram to that of the reflected diagram. -/
theorem flip_basis (D : Diagram n n) : flip (basis k δ n D) = basis k δ n D.flip := by
  rw [basis_apply, basis_apply]
  exact End.ext (flipLin_single D (1 : k))

/-- Reflecting twice is the identity. -/
theorem flip_flip (x : TL k δ n) : flip (flip x) = x :=
  End.ext (flipLin_flipLin x.asHom)

/-- Reflection reverses products. -/
theorem flip_mul (x y : TL k δ n) : flip (x * y) = flip y * flip x :=
  End.ext (flipLin_compose δ y.asHom x.asHom)

/-- Adding a strand to a basis diagram. -/
theorem addStrand_basis (D : Diagram n n) :
    addStrand k δ n (basis k δ n D) = basis k δ (n + 1) (D.tensor (Diagram.id 1)) := by
  rw [basis_apply, basis_apply]
  apply End.ext
  show tensorLin (Finsupp.single D (1 : k)) (Finsupp.single (Diagram.id 1) 1) =
    Finsupp.single (D.tensor (Diagram.id 1)) (1 : k)
  rw [tensorLin_single_single, mul_one]

/-- Adding a strand preserves the unit. -/
theorem addStrand_one : addStrand k δ n 1 = 1 := by
  rw [← basis_id, addStrand_basis, Diagram.tensor_id, basis_id]

/-- Adding a strand preserves products. -/
theorem addStrand_mul (x y : TL k δ n) :
    addStrand k δ n (x * y) = addStrand k δ n x * addStrand k δ n y := by
  have key : ∀ x y : Diagram n n →₀ k,
      tensorLin (compose δ y x) (Finsupp.single (Diagram.id 1) 1) =
        compose δ (tensorLin y (Finsupp.single (Diagram.id 1) 1))
          (tensorLin x (Finsupp.single (Diagram.id 1) 1)) := by
    intro x y
    rw [compose_tensorLin, compose_id_left]
  exact End.ext (key x.asHom y.asHom)

/-- Adding a strand on the right, as a homomorphism of algebras. -/
noncomputable def addStrandHom (k : Type u) [CommRing k] (δ : k) (n : ℕ) :
    TL k δ n →ₐ[k] TL k δ (n + 1) :=
  AlgHom.ofLinearMap (addStrand k δ n) addStrand_one addStrand_mul

/-- The algebra map that adds a strand is the linear map `addStrand`. -/
theorem addStrandHom_apply (x : TL k δ n) : addStrandHom k δ n x = addStrand k δ n x :=
  rfl

/-- A generator is the basis vector of its diagram. -/
theorem gen_eq (i : ℕ) (h : i + 1 < n) : gen k δ i h = basis k δ n (Diagram.cupCap i h) :=
  rfl

/-- Reflection fixes the generators. -/
theorem flip_gen (i : ℕ) (h : i + 1 < n) : flip (gen k δ i h) = gen k δ i h := by
  rw [gen_eq, flip_basis, Diagram.flip_cupCap]

/-- Adding a strand sends a generator to the generator at the same place. -/
theorem addStrand_gen (i : ℕ) (h : i + 1 < n) :
    addStrand k δ n (gen k δ i h) = gen k δ i (Nat.lt_succ_of_lt h) := by
  rw [gen_eq, addStrand_basis, Diagram.cupCap_tensor_id, gen_eq]

/-- A diagram with an arc joining the top points `i` and `i + 1` is multiplied by `δ` when the
generator at `i` is put on top of it. -/
theorem gen_mul_basis_of_top_arc (i : ℕ) (h : i + 1 < n) (D : Diagram n n)
    (hD : D.1 (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩) :
    gen k δ i h * basis k δ n D = δ • basis k δ n D := by
  rw [gen_eq, basis_mul_basis, Diagram.comp_cupCap_of_top_arc i h D hD,
    Diagram.loops_cupCap_of_top_arc i h D hD, pow_one]

/-- The square of a generator is `δ` times the generator. -/
theorem gen_mul_self (i : ℕ) (h : i + 1 < n) : gen k δ i h * gen k δ i h = δ • gen k δ i h :=
  gen_mul_basis_of_top_arc i h (Diagram.cupCap i h) (cupCapPartner_inr_left i h)

end TL

end CatLib.TemperleyLieb
