/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:34:54 +08:00
-/
module

public import CatLib.Models.SlTwo.TableComparison
public import CatLib.Models.SlTwo.Bracket
public import CatLib.Models.SlTwo.BraidImages
public import CatLib.Models.SlTwo.Four
public import CatLib.FusionCategory.GoodReduction.Dimension

/-!
# Intrinsic parameters of a level-four realization

A choice of fundamental simple determines the labelling. There are two
choices, of weights one and three. For each choice the self-duality loop
has square three, and in a braided realization the two-channel bracket
has order twenty-four.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour
open CategoryTheory MonoidalCategory FusionCenter ArtinBraid.Kauffman
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The two spinors are the only interchangeable labels. -/
def swap : Equiv.Perm (Weight 4) := Equiv.swap 1 3

theorem swap_table (i j l : Weight 4) :
    table 4 (swap i) (swap j) (swap l) = table 4 i j l := by
  revert i j l
  decide +kernel

variable {C D : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* D] [FusionCategory ℂ D]
    (e : Weight 4 ≃ SimpleClass C) (he : categoryTable ℂ e = table 4)
    (f : Weight 4 ≃ SimpleClass D) (hf : categoryTable ℂ f = table 4)

include he in
theorem swap_rule : categoryTable ℂ (swap.trans e) = table 4 := by
  funext i j l
  change categoryTable ℂ e (swap i) (swap j) (swap l) = _
  rw [he, swap_table]

include he in
/-- Any two numberings of the same fusion category differ at most by exchanging
the two simple objects of dimension √3. -/
theorem labels_eq_or_swap (g : Weight 4 ≃ SimpleClass C) (hg : categoryTable ℂ g = table 4) :
    g = e ∨ g = swap.trans e := by
  let p := g.trans e.symm
  have pe (i) : e (p i) = g i := e.apply_symm_apply _
  have mul (i j l) : table 4 (p i) (p j) (p l) = table 4 i j l := by
    conv_lhs => rw [← he]
    conv_rhs => rw [← hg]
    simp only [categoryTable, pe]
  have ne {i j} (h : i ≠ j) : p i ≠ p j := p.injective.ne h
  have p0 : p 0 = 0 := e.injective ((pe 0).trans ((vacuum_label g hg).trans (vacuum_label e he).symm))
  have p2 : p 2 = 2 := by
    have unique : ∀ i : Weight 4, i ≠ 0 → table 4 i i i = table 4 2 2 2 → i = 2 := by decide
    exact unique _ (by rw [← p0]; exact ne (by decide)) (mul 2 2 2)
  have odd : ∀ i : Weight 4, i ≠ 2 → table 4 i i 2 = 1 → i = 1 ∨ i = 3 := by decide
  have p1 := odd (p 1) (by rw [← p2]; exact ne (by decide)) (by rw [← p2,mul]; rfl)
  have p3 := odd (p 3) (by rw [← p2]; exact ne (by decide)) (by rw [← p2,mul]; rfl)
  have p4 : p 4 = 4 := by
    have unique : ∀ i : Weight 4, i ≠ 0 → table 4 i i 2 = 0 → i = 4 := by decide
    exact unique _ (by rw [← p0]; exact ne (by decide)) (by rw [← p2,mul]; rfl)
  have diff : p 1 ≠ p 3 := ne (by decide)
  rcases p1 with h1 | h1 <;> rcases p3 with h3 | h3
  · exact (diff (h1.trans h3.symm)).elim
  · left
    ext i
    exact (pe i).symm.trans (congrArg e (by fin_cases i <;> assumption))
  · right
    ext i
    refine (pe i).symm.trans (congrArg e (show p i = swap i from ?_))
    fin_cases i <;> first | exact p0 | exact p2 | exact h1 | exact h3 | exact p4
  · exact (diff (h1.trans h3.symm)).elim

/-- A pairing on the chosen spinor. Its scalar invariants below are
independent of this choice. -/
@[instance_reducible] def pairing : ExactPairing (e 1).rep (e 1).rep :=
  exactPairingCongrRight (X := (e 1).rep) ((selfDual_of_table e he) (e 1)).some

/-- The scalar of a closed fundamental self-pairing. -/
def loop : ℂ := pairingTrace ℂ (pairing e he) (pairing e he)

theorem loop_eq {X : C} (u : X ≅ (e 1).rep) (p : ExactPairing X X) :
    loop e he = pairingTrace ℂ p p := by
  obtain ⟨q,hq⟩ := SelfPairing.transport u p
  apply (pairingTrace_eq_iff ℂ (pairing e he) (pairing e he) _).mpr
  have equal := SelfPairing.loop_eq (k := ℂ) (pairing e he) q
    (fun a => ⟨endScalar ℂ a,(HasScalarEnd.smul_id a).symm⟩)
  exact equal.trans (hq.trans (pairingTrace_asHom ℂ p p))

theorem loop_closure :
    letI := pairing e he
    η_ (e 1).rep (e 1).rep ≫ ε_ (e 1).rep (e 1).rep = loop e he • 𝟙 (𝟙_ C) :=
  pairingTrace_asHom ℂ (pairing e he) (pairing e he)

/-- Weak integrality identifies the squared norm with the squared FP dimension. -/
theorem loop_sq : loop e he ^ 2 = 3 := by
  let := SimpleClass.fintype ℂ C
  have pu := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
    ((weaklyIntegral_iff ℂ e he).mpr (by decide))
  obtain ⟨p,_⟩ := spherical_of_table e he
  rw [sq]
  change pairingNorm ℂ (pairing e he) (pairing e he) = _
  rw [pairingNorm_eq ℂ (pairing e he) (pairing e he) (p.iso.app (e 1).rep), squaredNorm_eq_fpDim_sq pu,
    ← categoryTable_fpDim ℂ e, he, fpDim_eq, SU2.Four.fundamental,
    ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem map_loop (F : C ⥤ D) [F.Monoidal] [F.Linear ℂ]
    (u : F.obj (e 1).rep ≅ (f 1).rep) : loop e he = loop f hf := by
  let := pairing e he
  rw [loop_eq f hf u (mapExactPairing F _ _)]
  exact ((pairingTrace_eq_iff ℂ _ _ _).mpr
    (SelfPairing.map_loop F (pairing e he) _ (loop_closure e he))).symm

/-- Classification with the chosen spinor fixed. -/
theorem tensor_marked_iff :
    (∃ (E : C ≌ D) (_ : E.functor.Monoidal), E.functor.Linear ℂ ∧
       ∀ i, Nonempty (E.functor.obj (e i).rep ≅ (f i).rep)) ↔ loop e he = loop f hf := by
  constructor
  · rintro ⟨E,m,l,w⟩
    exact map_loop e he f hf E.functor (w 1).some
  intro a
  let := pairing e he
  let := pairing f hf
  have b := loop_closure e he
  rw [a] at b
  exact tensor_equivalence_of_loop e he f hf (by decide) (Iso.refl (e 1).rep) (Iso.refl (f 1).rep)
    b (loop_closure f hf)

variable [BraidedCategory C] [BraidedCategory D]

theorem bracket_data :
    letI := pairing e he
    ∃ A : ℂ, IsPrimitiveRoot (A ^ 4) 6 ∧
      η_ (e 1).rep (e 1).rep ≫ ε_ (e 1).rep (e 1).rep =
        (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C) ∧
      (β_ (e 1).rep (e 1).rep).hom = A • 𝟙 _ +
        A⁻¹ • (ε_ (e 1).rep (e 1).rep ≫ η_ (e 1).rep (e 1).rep) := by
  let := pairing e he
  exact fundamental_bracket e he (by decide) (Iso.refl (e 1).rep)

/-- The braid eigenvalue on the nontrivial channel of the fundamental square. -/
def bracket : ℂ := (bracket_data e he).choose

/-- The order of the fourth power forces order twenty-four. -/
theorem bracket_primitive : IsPrimitiveRoot (bracket e he) 24 := by
  let a := bracket e he
  have root : IsPrimitiveRoot (a ^ 4) 6 := (bracket_data e he).choose_spec.1
  have bound : orderOf a ∣ 24 := orderOf_dvd_of_pow_eq_one
    (show a ^ (4 * 6) = 1 by rw [pow_mul,root.pow_eq_one])
  have size : orderOf a ≤ 24 := Nat.le_of_dvd (by decide) bound
  have test : ∀ n : Fin 25, 6 = n.val / Nat.gcd n.val 4 → n.val = 24 := by decide
  have eq := root.eq_orderOf
  rw [orderOf_pow' a (by decide : 4 ≠ 0)] at eq
  rw [← test ⟨orderOf a,by omega⟩ eq]
  exact IsPrimitiveRoot.orderOf a

theorem loop_bracket : loop e he = Bracket.loop (bracket e he) :=
  (pairingTrace_eq_iff ℂ (pairing e he) (pairing e he) _).mpr
    (bracket_data e he).choose_spec.2.1

/-- The bracket square, which forgets the generator marking, still gives the loop. -/
theorem loop_bracket_sq :
    loop e he = -(bracket e he ^ 2 + (bracket e he ^ 2)⁻¹) := by
  rw [loop_bracket,Bracket.loop,inv_pow]
  ring

theorem bracket_crossing :
    letI := pairing e he
    (β_ (e 1).rep (e 1).rep).hom = bracket e he • 𝟙 _ +
      (bracket e he)⁻¹ • (ε_ (e 1).rep (e 1).rep ≫ η_ (e 1).rep (e 1).rep) :=
  (bracket_data e he).choose_spec.2.2

theorem bracket_eq {X : C} (u : X ≅ (e 1).rep) [ExactPairing X X] {a : ℂ}
    (b : (β_ X X).hom = a • 𝟙 _ + a⁻¹ • (ε_ X X ≫ η_ X X)) : bracket e he = a := by
  let := pairing e he
  exact ((preservesCrossing_iff (𝟭 C) u b (bracket_crossing e he) (loop_closure e he)
    (by rw [loop_sq]; norm_num)).mp (Functor.LaxBraided.braided X X)).symm

theorem map_bracket (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ]
    (u : F.obj (e 1).rep ≅ (f 1).rep) : bracket e he = bracket f hf := by
  let := pairing e he
  let := pairing f hf
  exact (preservesCrossing_iff F u (bracket_crossing e he) (bracket_crossing f hf)
    (loop_closure f hf) (by rw [loop_sq]; norm_num)).mp (Functor.LaxBraided.braided _ _)

/-- Equality of the braid parameters realizes the prescribed identification of labels. -/
theorem braided_marked_iff :
    (∃ E : LinearBraidedEquivalence ℂ C D, ∀ i,
      Nonempty (E.equiv.functor.obj (e i).rep ≅ (f i).rep)) ↔ bracket e he = bracket f hf := by
  constructor
  · rintro ⟨E,w⟩
    exact map_bracket e he f hf E.equiv.functor (w 1).some
  intro a
  let := pairing e he
  let := pairing f hf
  have b := bracket_crossing e he
  have c := loop_closure e he
  rw [a] at b
  rw [loop_bracket,a,← loop_bracket] at c
  exact braided_equivalence_of_bracket e he f hf (by decide) (Iso.refl (e 1).rep) (Iso.refl (f 1).rep)
    c (loop_closure f hf) b (bracket_crossing f hf)

end CatLib.SlTwo.LevelFour
