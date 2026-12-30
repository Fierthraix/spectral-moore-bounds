module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.List.Basic

/-!
# Divisor coverage with explicit prime powers

Check a prime-power decomposition of k and a single prime power for k−1.
Enumerating products of their subpowers gives every prospective class size.
The order of the factors need not be canonical and repeats are permitted.
-/

@[expose] public section
namespace MooreArithmetic.FastCoverage

/-- Test odd trial divisors starting at d. A successful exit requires
the next trial divisor to lie above the square root, even at zero fuel. -/
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (n < d*d)
  | fuel+1, d =>
    if n < d*d then true else (n % d != 0) && trial n fuel (d+2)

private theorem trial_sound (n fuel d : ℕ) (hd : d%2 = 1)
    (h : trial n fuel d = true) (m : ℕ) (hm : m%2 = 1)
    (hle : d ≤ m) (hs : m*m ≤ n) : ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero =>
    rw [trial, decide_eq_true_eq] at h
    exact (h.not_ge ((Nat.mul_self_le_mul_self hle).trans hs)).elim
  | succ f ih =>
    rw [trial, ite_eq_right (not_lt.mpr ((Nat.mul_self_le_mul_self hle).trans hs)),
      Bool.and_eq_true] at h
    rcases hle.eq_or_lt with rfl | hlt
    · simpa [Nat.dvd_iff_mod_eq_zero] using h.1
    · exact ih (d+2) (by omega) h.2 (by omega)

/-- Trial division only as far as the square root. -/
def smallPrimeCheck (p : ℕ) : Bool :=
  (p == 2) || (decide (2 < p) && (p % 2 == 1) && trial p p 3)

private theorem smallPrimeSound (p : ℕ) (h : smallPrimeCheck p = true) : p.Prime := by
  simp only [smallPrimeCheck, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨hp,h2⟩,ht⟩
  · exact Nat.prime_two
  refine Nat.prime_def_le_sqrt.mpr ⟨hp.le, ?_⟩
  intro m hm hsm hmp
  have ho : m%2 = 1 := Nat.two_dvd_ne_zero.mp
    (fun hdiv => (Nat.two_dvd_ne_zero.mpr h2) (dvd_trans hdiv hmp))
  exact trial_sound p p 3 (by decide) ht m ho (by omega) (Nat.le_sqrt.mp hsm) hmp

/-- A shared numeral so each trial can reduce a single gcd. -/
def factorial1000 : ℕ :=
  402387260077093773543702433923003985719374864210714632543799910429938512398629020592044208486969404800479988610197196058631666872994808558901323829669944590997424504087073759918823627727188732519779505950995276120874975462497043601418278094646496291056393887437886487337119181045825783647849977012476632889835955735432513185323958463075557409114262417474349347553428646576611667797396668820291207379143853719588249808126867838374559731746136085379534524221586593201928090878297308431392844403281231558611036976801357304216168747609675871348312025478589320767169132448426236131412508780208000261683151027341827977704784635868170164365024153691398281264810213092761244896359928705114964975419909342221566832572080821333186116811553615836546984046708975602900950537616475847728421889679646244945160765353408198901385442487984959953319101723355556602139450399736280750137837615307127761926849034352625200015888535147331611702103968175921510907788019393178114194545257223865541461062892187960223838971476088506276862967146674697562911234082439208160153780889893964518263243671616762179168909779911903754031274622289988005195444414282012187361745992642956581746628302955570299024324153181617210465832036786906117260158783520751516284225540265170483304226143974286933061690897968482590125458327168226458066526769958652682272807075781391858178889652208164348344825993266043367660176999612831860788386150279465955131156552036093988180612138558600301435694527224206344631797460594682573103790084024432438465657245014402821885252470935190620929023136493273497565513958720559654228749774011413346962715422845862377387538230483865688976461927383814900140767310446640259899490222221765904339901886018566526485061799702356193897017860040811889729918311021171229845901641921068884387121855646124960798722908519296819372388642614839657382291123125024186649353143970137428531926649875337218940694281434118520158014123344828015051399694290153483077644569099073152433278288269864602789864321139083506217095002597389863554277196742822248757586765752344220207573630569498825087968928162753848863396909959826280956121450994871701244516461260379029309120889086942028510640182154399457156805941872748998094254742173582401063677404595741785160829230135358081840096996372524230560855903700624271243416909004153690105933983835777939410970027753472000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem factorial1000_eq : factorial1000 = Nat.factorial 1000 := by
  decide +kernel

/-- Above 1000 and up to one million, trial divisors are precisely
screened by the gcd with 1000 factorial. -/
def primeCheck (p : ℕ) : Bool :=
  if 1000 < p ∧ p ≤ 1000000 then Nat.gcd p factorial1000 == 1 else smallPrimeCheck p

theorem prime_sound (p : ℕ) (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  next hp =>
    rw [beq_iff_eq, factorial1000_eq] at h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm hms hmp
    have hle : m ≤ 1000 := Nat.mul_self_le_mul_self_iff.mp ((Nat.le_sqrt.mp hms).trans hp.2)
    have hdiv := Nat.dvd_gcd hmp (Nat.dvd_factorial (by omega) hle)
    rw [h, Nat.dvd_one] at hdiv
    omega
  next => exact smallPrimeSound p h

def product : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::fs => p^e * product fs

/-- Add a new factor block. The old divisor list appears once for each
power from 0 through the supplied exponent. -/
def grow (ds : List ℕ) (f : ℕ × ℕ) : List ℕ :=
  (List.range (f.2+1)).flatMap fun i => ds.map fun a => f.1^i * a

private theorem grow_sound {n p e a : ℕ} {ds : List ℕ}
    (hp : p.Prime) (h : ∀ t, t ∣ n → t ∈ ds) (hd : a ∣ n * p^e) :
    a ∈ grow ds (p,e) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi),
    List.mem_map.mpr ⟨x,h x hx,mul_comm _ _⟩⟩

private theorem fold_sound (fs : List (ℕ × ℕ))
    (hf : fs.all (fun v => primeCheck v.1) = true)
    (n : ℕ) (ds : List ℕ) (h : ∀ t, t ∣ n → t ∈ ds) :
    ∀ a, a ∣ n * product fs → a ∈ fs.foldl grow ds := by
  induction fs generalizing n ds with
  | nil => simpa [product] using h
  | cons v fs ih =>
    obtain ⟨p,e⟩ := v
    rw [List.all_cons, Bool.and_eq_true] at hf
    intro a hd
    rw [product, ← mul_assoc] at hd
    exact ih hf.2 (n * p^e) (grow ds (p,e))
      (fun _ => grow_sound (prime_sound _ hf.1) h) a hd

/-- All candidate class sizes generated by the supplied factorization. -/
def candidates (k q e : ℕ) (fs : List (ℕ × ℕ)) : List ℕ :=
  (grow (fs.foldl grow [1]) (q,e)).filter fun a => decide (1 < a ∧ a ≤ k)

def check (k q e : ℕ) (fs : List (ℕ × ℕ)) (classes : List ℕ) : Bool :=
  primeCheck q && decide (0 < e) && (q^e == k-1) &&
    (product fs == k) && fs.all (fun f => primeCheck f.1) &&
    (candidates k q e fs == classes)

/-- The checker proves both the field-construction hypothesis and the
coverage needed to rule out every class size larger than one. -/
theorem sound (k q e : ℕ) (fs : List (ℕ × ℕ)) (classes : List ℕ)
    (hc : check k q e fs classes = true) :
    IsPrimePow (k-1) ∧ ∀ a : ℕ, 1 < a → a ≤ k → a ∣ k*(k-1) → a ∈ classes := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hp,he⟩,hq⟩,hk⟩,hf⟩,rfl⟩ := hc
  have hprime := prime_sound q hp
  refine ⟨(isPrimePow_nat_iff _).mpr ⟨q,e,hprime,he,hq⟩, ?_⟩
  intro a ha hu hd
  have hdiv := fold_sound fs hf 1 [1] (by simp [Nat.dvd_one])
  rw [one_mul, hk] at hdiv
  rw [← hq] at hd
  exact List.mem_filter.mpr ⟨grow_sound hprime hdiv hd, decide_eq_true ⟨ha,hu⟩⟩

end MooreArithmetic.FastCoverage
