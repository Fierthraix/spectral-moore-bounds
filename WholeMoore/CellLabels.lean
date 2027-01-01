module

public import CellDefs

/-!
# Labelling and compatibility

Represent the cells by matrices of zeroes and ones. Compatibility is
exactly the matrix identity needed for compression.
-/

@[expose] public section

namespace MooreDensity.Cells

open Finset Matrix SimpleGraph SharpMoore SharpMoore.General

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P L : Finset V} {k r b : ℕ}

theorem labels [Nonempty V] (h : Setup G k (Real.sqrt k)) (hk : 17 ≤ k)
    (D : CompatibleCells G r) (hp : Half G P) (e : I ≃ ↥P)
    (hr : 0 < r) (hb : b*r = Fintype.card I) :
    ∃ g : I → Fin b, Function.Surjective g ∧
      (∀ j, (univ.filter (fun i => g i = j)).card = r) ∧
      ∀ i j, (g i = g j ↔ (e j).val ∈ D.cell (e i).val) := by
  let C := univ.image fun i => D.cell (e i).val
  let f : I → ↥C := fun i => ⟨D.cell (e i).val,mem_image_of_mem _ (mem_univ i)⟩
  have hf : Function.Surjective f := by
    rintro ⟨_,hc⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact ⟨i,rfl⟩
  have he (i j : I) : f i = f j ↔ (e j).val ∈ D.cell (e i).val := by
    rw [← Subtype.val_inj]
    change D.cell _ = D.cell _ ↔ _
    exact ⟨fun h => h.symm ▸ D.self _,fun hw => (D.same _ _ hw).symm⟩
  have hu (i : I) : (univ.filter (fun j => f j = f i)).card = r := by
    rw [← D.size (e i).val]
    apply card_bij (fun j _ => (e j).val)
    · intro j hj
      exact (he i j).mp (mem_filter.mp hj).2.symm
    · intro j _ k _ eq
      exact e.injective (Subtype.ext eq)
    · intro v hv
      have hve := same_class_side h (Or.inr hk) hp (e i).property (D.sub _ hv)
      obtain ⟨j,hj⟩ := e.surjective ⟨v,hve⟩
      have hj' : (e j).val = v := congrArg Subtype.val hj
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,((he i j).mpr (by rwa [hj'])).symm⟩,hj'⟩
  have ht (c : ↥C) : (univ.filter (fun i => f i = c)).card = r := by
    obtain ⟨i,rfl⟩ := hf c
    exact hu i
  have hc : Fintype.card ↥C = b := by
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [hb]
    have hs := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)
    simpa only [ht,sum_const,smul_eq_mul,card_univ] using hs.symm
  let φ := Fintype.equivFinOfCardEq hc
  refine ⟨φ ∘ f,φ.surjective.comp hf,?_,?_⟩
  · intro j
    obtain ⟨c,rfl⟩ := φ.surjective j
    simpa only [Function.comp_apply,φ.injective.eq_iff] using ht c
  · intro i j
    rw [Function.comp_apply,Function.comp_apply,φ.injective.eq_iff,he]

omit [Fintype I] in
theorem factor {d : ℕ} (D : CompatibleCells G r) (e : I ≃ ↥P)
    (s : I → Fin b) (g : I → Fin d) (hg : Function.Surjective g)
    (hs : ∀ i j, s i = s j ↔ (e j).val ∈ twins G (e i).val)
    (he : ∀ i j, g i = g j ↔ (e j).val ∈ D.cell (e i).val) :
    ∃ S : Matrix (Fin b) (Fin d) ℤ, slots s = S * slots g := by
  choose t ht using hg
  have hu (i : I) : s (t (g i)) = s i :=
    (hs _ _).mpr (D.sub _ ((he _ _).mp (ht (g i))))
  refine ⟨slots (s ∘ t),?_⟩
  ext i j
  simp [slots, Matrix.mul_apply, mul_ite, hu]

private theorem cell_count [Nonempty V] (h : Setup G k (Real.sqrt k)) (hk : 17 ≤ k)
    (D : CompatibleCells G r) (hp : Half G P) (e : I ≃ ↥P) (f : I ≃ ↥L)
    (g : I → Fin b) (he : ∀ i j, g i = g j ↔ (e j).val ∈ D.cell (e i).val)
    (i j : I) :
    (((slots g)ᵀ * slots g) * links G e f) i j =
      ((D.cell (e i).val ∩ G.neighborFinset (f j).val).card : ℤ) := by
  let p := fun a => g i = g a ∧ G.Adj (f j).val (e a).val
  have hv : (((slots g)ᵀ * slots g) * links G e f) i j =
      ((univ.filter p).card:ℤ) := by
    rw [Matrix.mul_apply,← sum_boole]
    apply sum_congr rfl
    intro a _
    simp only [slots_gram,links,of_apply]
    split_ifs <;> simp_all
  rw [hv]
  norm_cast
  apply card_bij (fun a _ => (e a).val)
  · intro a ha
    simpa only [mem_inter,mem_neighborFinset,← he] using (mem_filter.mp ha).2
  · intro a _ b _ eq
    exact e.injective (Subtype.ext eq)
  · intro v hv
    simp only [mem_inter,mem_neighborFinset] at hv
    have hvP := same_class_side h (Or.inr hk) hp (e i).property (D.sub _ hv.1)
    obtain ⟨a,ha⟩ := e.surjective ⟨v,hvP⟩
    have ha' : (e a).val = v := congrArg Subtype.val ha
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,by unfold p; rwa [he,ha']⟩,ha'⟩

theorem balanced [Nonempty V] (h : Setup G k (Real.sqrt k)) (hk : 17 ≤ k)
    (D : CompatibleCells G r) (hp : Half G P) (hl : Half G L) (e : I ≃ ↥P) (f : I ≃ ↥L)
    (g t : I → Fin b) (he : ∀ i j, g i = g j ↔ (e j).val ∈ D.cell (e i).val)
    (hf : ∀ i j, t i = t j ↔ (f j).val ∈ D.cell (f i).val) :
    (slots t)ᵀ * slots t * links G f e = links G f e * ((slots g)ᵀ * slots g) := by
  have et : links G f e * ((slots g)ᵀ * slots g) =
      ((slots g)ᵀ * slots g * links G e f)ᵀ := by
    rw [transpose_mul,transpose_mul,transpose_transpose,links_flip]
  ext i j
  rw [et,transpose_apply,cell_count h hk D hl f e t hf,cell_count h hk D hp e f g he,D.balanced]

end MooreDensity.Cells
