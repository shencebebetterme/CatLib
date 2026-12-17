/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:22:55 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.ShuffleGroup
public import CatLib.RepresentationTheory.OrientedBrauer.ShorterRows
public import CatLib.RepresentationTheory.PartitionDiagram.PermutationPart

/-! # Maschke's theorem for new summands of a Brauer row

Reduce a circuit modulo the shorter rows, then take an inner inverse
in the group algebra of through-strand shuffles. Compression to the
summand retains the inner inverse identity. This uses neither a
genericity condition on t nor a splitting assumption on k.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits AdditiveEnvelope
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] {t : k} {σ : Option k} {l : List Bool}
    {V : Completed t σ} {G : Type} [Group G]

local notation "w" => word t σ
local notation "I" => inclusion (Word t σ)

/-- The linear extension of the group action on a row. -/
def shuffleAction (ρ : G →* End ((I).obj (w l))) :
    k[G] →ₗ[k] ((I).obj (w l) ⟶ (I).obj (w l)) :=
  End.linearEquiv.toLinearMap ∘ₗ (MonoidAlgebra.lift k _ _ ρ).toLinearMap

theorem approx_shuffle (h : NewAt V l) (r : Retract V ((I).obj (w l)))
    (ρ : G →* End ((I).obj (w l)))
    (sur : ∀ f : w l ⟶ w l, Shuffle f → ∃ g : G, (ρ g).asHom = (I).map f)
    {f : w l ⟶ w l} (e : Circuit f) :
    ∃ a : k[G],
      r.i ≫ shuffleAction ρ a = r.i ≫ (I).map f ∧
      shuffleAction ρ a ≫ r.r = (I).map f ≫ r.r := by
  have mem := e.reduced.mem_span rfl
  clear e
  induction mem using Submodule.span_induction with
  | mem g hg =>
    rcases hg with hs | ⟨m,b,c,lt,rfl⟩
    · obtain ⟨x,hx⟩ := sur g hs
      refine ⟨MonoidAlgebra.of k G x,?_⟩
      have eq : shuffleAction ρ (MonoidAlgebra.of k G x) = (I).map g := by
        change ((MonoidAlgebra.lift k _ _ ρ) _).asHom = _
        rw [MonoidAlgebra.lift_of]
        exact hx
      rw [eq]
      exact ⟨rfl,rfl⟩
    · refine ⟨0,?_⟩
      rw [map_zero, Functor.map_comp, ← Category.assoc r.i,
        (h.all_rows lt).1 (r.i ≫ (I).map b), Category.assoc,
        (h.all_rows lt).2 ((I).map c ≫ r.r)]
      simp
  | zero => exact ⟨0,by rw [map_zero,Functor.map_zero]; exact ⟨rfl,rfl⟩⟩
  | add _ _ _ _ i j =>
    obtain ⟨a,u,v⟩ := i
    obtain ⟨b,z,w'⟩ := j
    exact ⟨a+b,by simp only [map_add,Functor.map_add,Preadditive.comp_add,
      Preadditive.add_comp,u,v,z,w',and_self]⟩
  | smul c _ _ i =>
    obtain ⟨a,u,v⟩ := i
    exact ⟨c • a,by simp only [map_smul,Functor.map_smul,Linear.comp_smul,
      Linear.smul_comp,u,v,and_self]⟩

variable [CharZero k]

theorem regular_circuit (h : NewAt V l) (r : Retract V ((I).obj (w l)))
    (f : V ⟶ V) {F : w l ⟶ w l} (hf : (I).map F = r.r ≫ f ≫ r.i) (e : Circuit F) :
    ∃ g : V ⟶ V, f ≫ g ≫ f = f := by
  obtain ⟨G,grp,fin,ρ,sur⟩ := shuffle_group t σ l
  obtain ⟨a,u,v⟩ := approx_shuffle h r ρ sur e
  rw [hf, ← Category.assoc, r.retract, Category.id_comp] at u
  rw [hf, Category.assoc, Category.assoc, r.retract, Category.comp_id] at v
  obtain ⟨b,hb⟩ := PartitionDiagram.regular_group_algebra a
  have id : shuffleAction ρ a ≫ shuffleAction ρ b ≫ shuffleAction ρ a = shuffleAction ρ a := by
    have eq := congrArg (shuffleAction ρ) hb
    change ((MonoidAlgebra.lift k _ _ ρ) (a*b*a)).asHom = _ at eq
    rw [map_mul,map_mul,End.mul_asHom,End.mul_asHom] at eq
    exact eq
  refine ⟨r.i ≫ shuffleAction ρ b ≫ r.r,?_⟩
  have q := congrArg (fun m => (r.i ≫ m) ≫ r.r) id
  rw [← Category.assoc r.i,u] at q
  simp only [Category.assoc,v,r.retract,Category.comp_id] at q
  simpa only [Category.assoc] using q

/-- Every endomorphism of a new summand has an inner inverse. -/
theorem regular_new (h : NewAt V l) (r : Retract V ((I).obj (w l))) (f : V ⟶ V) :
    ∃ g : V ⟶ V, f ≫ g ≫ f = f := by
  let e := (I).mapIso (rowIso (w l))
  let r' : Retract V ((I).obj (w (prepend σ (w l).boundary []))) :=
    ⟨r.i ≫ e.hom,e.inv ≫ r.r,by simp [Category.assoc,r.retract]⟩
  have h' : NewAt V (prepend σ (w l).boundary []) := by
    intro m c lt
    rw [length_normalized] at lt
    exact h m c lt
  obtain ⟨F,hf⟩ := (I).map_surjective (r.r ≫ f ≫ r.i)
  refine regular_circuit h' r' f (F := flatEnd F) ?_ (encodes_all F [])
  have eF : flatEnd F = (rowIso (w l)).inv ≫ F ≫ (rowIso (w l)).hom := by
    rw [rowIso_end, Iso.inv_hom_id_assoc]
  rw [eF,Functor.map_comp,Functor.map_comp,hf]
  simp only [r',e,Functor.mapIso_inv,Functor.mapIso_hom,Category.assoc]

end CatLib.OrientedBrauer
