module

public import CatLib.Modular.WZW.TypeASubsets
public import CatLib.Modular.WZW.VacuumExtensions
public import CatLib.Modular.WZW.SurvivingSteps

/-! # Tensor generation by the vector representation of type A

The successive exterior weights are joined by the vector letters. Once
these elementary summands split off, each fundamental line is a summand
of a vector word. Additive generation then gives every alcove label.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

section Words
variable {C : Type*} [Category* C] [MonoidalCategory C] {J : Type*} (G : J → C)

theorem generatorWord_append_singleton (u : List J) (j : J) :
    generatorWord G (u ++ [j]) = generatorWord G u ⊗ G j := by
  rw [generatorWord, List.foldl_append]
  rfl

/-- Concatenation of words represents the tensor product, with its associators. -/
def generatorWordAppend (u v : List J) :
    generatorWord G u ⊗ generatorWord G v ≅ generatorWord G (u ++ v) := by
  induction v using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    exact ρ_ _
  | append_singleton v j ih =>
    rw [← List.append_assoc, generatorWord_append_singleton, generatorWord_append_singleton]
    exact (α_ _ _ _).symm ≪≫ whiskerRightIso ih _

theorem retract_word_tensor {X Y : C} {u v : List J}
    (x : Retract X (generatorWord G u)) (y : Retract Y (generatorWord G v)) :
    Nonempty (Retract (X ⊗ Y) (generatorWord G (u ++ v))) :=
  ⟨(x.map (tensorRight Y)).trans ((y.map (tensorLeft (generatorWord G u))).trans
    (Retract.ofIso (generatorWordAppend G u v)))⟩

end Words

namespace WZW.TypeA
open DynkinType
attribute [local instance] DynkinType.LongestAction.projectedTensorCategory
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
variable (h : DynkinType.LongestAction (DynkinType.A n hn) k)
local notation "L" => Weight (T) k

local instance (priority := high) vectorQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

/-- A one-box addition that remains in the alcove is a summand of the vector product. -/
def VectorRetracts : Prop :=
  ∀ (a c : L) (j : Fin (n+1)), c.degree = a.degree + eps j →
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (exterior hn hk 1).integrableModule))

abbrev vector : h.Survivor := ⟨exterior hn hk 1, h.dimension_nonzero _⟩

abbrev exteriorLine (r : ℕ) :=
  h.survivingLine ⟨exterior hn hk r, h.dimension_nonzero _⟩

theorem exterior_succ_degree {r : ℕ} (hr : r < n+1) :
    (exterior hn hk (r+1)).degree = (exterior hn hk r).degree + eps ⟨r,hr⟩ := by
  ext i
  change (exteriorLabel (r+1) i : ℤ) = (exteriorLabel r i : ℤ) + eps ⟨r,hr⟩ i
  simp only [eps, exteriorLabel, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

local notation "G" => fun _ : Unit => h.survivingLine (vector hn hk h)
variable (r : VectorRetracts hn hk)
include r

/-- In particular each fundamental object occurs in a tensor power of the vector. -/
theorem exterior_word (m : ℕ) (hm : m ≤ n) :
    ∃ w, Nonempty (Retract (exteriorLine hn hk h m) (generatorWord (G) w)) := by
  induction m with
  | zero =>
    have e : exterior hn hk 0 = Weight.vacuum _ _ := by
      apply Subtype.ext
      funext i
      simp [exterior, exteriorLabel, Weight.vacuum]
    have d : (⟨exterior hn hk 0, h.dimension_nonzero _⟩ : h.Survivor) = h.survivingVacuum :=
      Subtype.ext e
    unfold exteriorLine
    rw [d]
    exact ⟨[], ⟨Retract.ofIso h.survivingVacuumIso⟩⟩
  | succ m ih =>
    obtain ⟨w,⟨x⟩⟩ := ih (by omega)
    obtain ⟨p⟩ := r _ _ _ (exterior_succ_degree hn hk (r := m) (by omega))
    let d := h.survivorRetract (a := ⟨exterior hn hk m, h.dimension_nonzero _⟩)
      (b := vector hn hk h) (c := ⟨exterior hn hk (m+1), h.dimension_nonzero _⟩) p
    refine ⟨w ++ [()], ?_⟩
    rw [generatorWord_append_singleton]
    exact ⟨d.trans (x.map (tensorRight ((G) ())))⟩

theorem vector_generates (a : h.Survivor) :
    ∃ w, Nonempty (Retract (h.survivingLine a) (generatorWord (G) w)) := by
  let P := fun x : L => ∃ w, Nonempty (Retract
    (h.survivingLine ⟨x,h.dimension_nonzero _⟩) (generatorWord (G) w))
  refine (Weight.fundamental_generates (T) k).induction (P := P) ?_ ?_ a.val
  · exact ⟨[], ⟨Retract.ofIso h.survivingVacuumIso⟩⟩
  · rintro i x y eq ⟨u,⟨rx⟩⟩
    have ei : (T).fundamental k i = exterior hn hk (i.val.val+1) := by
      apply Subtype.ext
      funext j
      simp [fundamental, exterior, exteriorLabel, Pi.single_apply, Fin.ext_iff]
    rw [ei] at eq
    obtain ⟨v,⟨ri⟩⟩ := exterior_word hn hk h r (i.val.val+1) i.val.isLt
    obtain ⟨p⟩ := Weight.retract_sum (exterior hn hk (i.val.val+1)) x y eq
    let d := h.survivorRetract (a := ⟨exterior hn hk (i.val.val+1), h.dimension_nonzero _⟩)
      (b := ⟨x,h.dimension_nonzero _⟩) (c := ⟨y,h.dimension_nonzero _⟩) p
    obtain ⟨q⟩ := retract_word_tensor (G) ri rx
    exact ⟨v ++ u,⟨d.trans q⟩⟩

/-- All tensor products are controlled by products with the vector line. -/
theorem survivingClosed_of_vector
    (step : ∀ a : h.Survivor, simpleSupport h.survivingSupport
      (h.survivingLine a ⊗ h.survivingLine (vector hn hk h))) :
    h.SurvivingClosed := by
  refine simpleSupport.tensor_of_generators h.survivingClasses h.survivingLine
    h.survivingRepIso h.projected_semisimple (G) ?_ (vector_generates hn hk h r)
  exact fun _ a => (simpleSupport h.survivingSupport).prop_of_mono (β_ _ _).hom (step a)

end WZW.TypeA
end CatLib
