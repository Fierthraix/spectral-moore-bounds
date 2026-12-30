module

public import GeneralSplit

/-!
# Realizing the class matrices from the two parts of the graph
-/

@[expose] public section
namespace SharpMoore.General
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V I : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℝ} {P L : Finset V}
variable {k : ℕ} (h : Setup G k s) (hn : 2*k^2 ≤ Fintype.card V ∨ 17 ≤ k)
include h hn

def links (G : SimpleGraph V) [DecidableRel G.Adj] (f : I ≃ ↥L) (e : I ≃ ↥P) :
    Matrix I I ℤ :=
  of fun i j => if G.Adj (e j).val (f i).val then 1 else 0

omit h hn [Fintype V] [Nonempty V] [Fintype I] [DecidableEq V] in
theorem links_flip (e : I ≃ ↥P) (f : I ≃ ↥L) :
    (links G f e)ᵀ = links G e f := by
  ext i j
  simp only [links,transpose_apply,of_apply]
  exact if_congr (G.adj_comm _ _) rfl rfl

theorem link_dot (hp : Half G P) (hl : L = Pᶜ) (e : I ≃ ↥P) (f : I ≃ ↥L)
    (i j : I) :
    ((links G f e)ᵀ * links G f e) i j = (common G (e i).val (e j).val).card := by
  let p := fun a => G.Adj (e i).val (f a).val ∧ G.Adj (e j).val (f a).val
  have hv : ((links G f e)ᵀ * links G f e) i j = ((univ.filter p).card:ℤ) := by
    rw [Matrix.mul_apply,← sum_boole]
    apply sum_congr rfl
    intro a _
    simp only [links,transpose_apply,of_apply]
    split_ifs <;> simp_all
  rw [hv]
  norm_cast
  apply card_bij (fun a _ => (f a).val)
  · intro a ha
    simpa [common] using (mem_filter.mp ha).2
  · intro a _ b _ eq
    exact f.injective (Subtype.ext eq)
  · intro v hv
    simp only [common,mem_inter,mem_neighborFinset] at hv
    have hvL : v ∈ L := by rw [hl]; exact opposite_adj h hn hp (e i).property hv.1
    obtain ⟨a,ha⟩ := f.surjective ⟨v,hvL⟩
    have ha' : (f a).val = v := congrArg Subtype.val ha
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,by unfold p; rwa [ha']⟩,ha'⟩

theorem link_sum (hp : Half G P) (hl : L = Pᶜ) (e : I ≃ ↥P) (f : I ≃ ↥L) (i : I) :
    ∑ j, (links G f e)ᵀ i j = k := by
  have he := link_dot h hn hp hl e f i i
  simp only [common,inter_self,card_neighborFinset_eq_degree,h.reg (e i).val,Matrix.mul_apply,
    transpose_apply] at he
  have ht (j : I) : links G f e j i * links G f e j i = links G f e j i := by
    simp only [links,of_apply]
    split <;> norm_num
  simp only [ht] at he
  simpa only [transpose_apply] using he

theorem link_gram [DecidableEq I] (hp : Half G P) (hl : L = Pᶜ)
    (e : I ≃ ↥P) (f : I ≃ ↥L) {b : ℕ} {g : I → Fin b}
    (hgt : ∀ i j, g i = g j ↔ (e j).val ∈ twins G (e i).val) :
    (links G f e)ᵀ * links G f e =
      (k:ℤ) • (1 : Matrix I I ℤ) + (slots g)ᵀ * (unity (Fin b) (Fin b) - 1) * slots g := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,slots_total]
  ext i j
  rw [link_dot h hn hp hl,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.sub_apply,slots_gram,smul_eq_mul]
  by_cases hij : i = j
  · subst j
    simp [common,h.reg (e i).val,unity]
  have hh : (e i).val ≠ (e j).val := fun he => hij (e.injective (Subtype.ext he))
  have he := common_or_class h hh (hp.same _ (e i).property _ (e j).property)
  simp only [he,← hgt,hij,ite_false,unity,of_apply]
  split <;> norm_num

theorem configuration (x : V) {a b : ℕ} (ha : 0 < a)
    (ht : ∀ x, (twins G x).card = a)
    (hv : Fintype.card V = 2*(k*(k-1)+a)) (hb : b*a = k*(k-1)+a) :
    Nonempty (Incidence (Fin (k*(k-1)+a)) (Fin b) k a) := by
  obtain ⟨hp,hl⟩ := both_halves h hn x
  let P := oddSet G x
  let L := (oddSet G x)ᶜ
  let I := Fin (k*(k-1)+a)
  have hi : Fintype.card I = k*(k-1)+a := Fintype.card_fin _
  let e : I ≃ ↥P := Fintype.equivOfCardEq (by
    rw [hi,Fintype.card_coe]; unfold P; have := hp.size; omega)
  let f : I ≃ ↥L := Fintype.equivOfCardEq (by
    rw [hi,Fintype.card_coe]; unfold L; have := hl.size; omega)
  have he : L = Pᶜ := rfl
  have hf : P = Lᶜ := by rw [he,compl_compl]
  obtain ⟨g,gs,gu,gt⟩ := class_labels h hn hp e ha ht (hb.trans hi.symm)
  obtain ⟨t,ts,tu,tt⟩ := class_labels h hn hl f ha ht (hb.trans hi.symm)
  obtain ⟨R,hr⟩ := slots_right g gs
  obtain ⟨U,hu⟩ := slots_right t ts
  have hg := link_gram h hn hp he e f gt
  have ht' := link_gram h hn hl hf f e tt
  rw [← links_flip,transpose_transpose] at ht'
  refine ⟨⟨links G f e,slots g,slots t,R,U,hr,hu,slots_uniform g gu,
    slots_uniform t tu,hg,ht',align_from_gram _ g t hg ht' ?_ (link_sum h hn hp he e f)⟩⟩
  have hs := link_sum h hn hl hf f e
  rw [links_flip] at hs
  exact hs

end
end SharpMoore.General
