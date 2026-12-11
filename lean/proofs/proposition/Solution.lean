import Target

open Filter Finset Topology
open scoped BigOperators Classical

private noncomputable def count (P : ℕ → Prop) (x : ℕ) : ℕ :=
  ((range x).filter P).card

private theorem count_add_period (P : ℕ → Prop) {period : ℕ}
    (hp : Function.Periodic P period) (q r : ℕ) :
    count P (q * period + r) = q * count P period + count P r := by
  classical
  let ind (k : ℕ) : ℕ := if P k then 1 else 0
  have hcount (x : ℕ) : count P x = ∑ k ∈ range x, ind k := by
    simp only [count, card_eq_sum_ones, sum_filter, ind]
  have hperiod : Function.Periodic ind period := fun k => by simp only [ind, hp k]
  have hsplit (n q : ℕ) :
      count P (q * period + n) = count P (q * period) + count P n := by
    simp only [hcount, sum_range_add]
    congr 1
    apply sum_congr rfl
    intro k _
    simpa only [add_comm, Nat.cast_id] using (hperiod.nat_mul q) k
  have hmul (q : ℕ) : count P (q * period) = q * count P period := by
    induction q with
    | zero => simp [count]
    | succ q ih => rw [Nat.succ_mul, hsplit, ih, Nat.succ_mul]
  rw [hsplit, hmul]

private theorem periodic_density (P : ℕ → Prop) {period : ℕ}
    (hp0 : 0 < period) (hp : Function.Periodic P period) :
    erdos692HasDensity {k | P k} ((count P period : ℝ) / period) := by
  classical
  let d : ℝ := (count P period : ℝ) / period
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hdc : count P period ≤ period := by
    simpa [count] using card_filter_le (s := range period) (p := P)
  have hd1 : d ≤ 1 := by
    dsimp [d]
    apply (div_le_one (by positivity : (0 : ℝ) < period)).mpr
    exact_mod_cast hdc
  have hcount (x : ℕ) :
      (count P x : ℝ) = d * (x : ℝ) + ((count P (x % period) : ℝ) - d * (x % period : ℕ)) := by
    have hqr : x / period * period + x % period = x := by
      simpa only [add_comm, mul_comm] using Nat.mod_add_div x period
    have h := count_add_period P hp (x / period) (x % period)
    rw [hqr] at h
    have hx := congrArg (fun n : ℕ => (n : ℝ)) hqr
    push_cast at hx
    rw [h]
    push_cast
    rw [← hx]
    dsimp [d]
    field_simp
    ring
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (period : ℝ)
  have hlower : Tendsto (fun x : ℕ => d - (period : ℝ) / x) atTop (𝓝 d) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim
  have hupper : Tendsto (fun x : ℕ => d + (period : ℝ) / x) atTop (𝓝 d) := by
    simpa only [add_zero] using tendsto_const_nhds.add hlim
  unfold erdos692HasDensity
  change Tendsto (fun x : ℕ => (count P x : ℝ) / x) atTop (𝓝 d)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
    have hr : (x % period : ℕ) ≤ period := (Nat.mod_lt _ hp0).le
    have hprod : d * (x % period : ℕ) ≤ period := by
      calc
        _ ≤ (1 : ℝ) * (x % period : ℕ) :=
          mul_le_mul_of_nonneg_right hd1 (by positivity)
        _ ≤ (period : ℝ) := by simpa only [one_mul] using
          (by exact_mod_cast hr : ((x % period : ℕ) : ℝ) ≤ period)
    have hx' : (0 : ℝ) < x := by positivity
    rw [sub_div' hx'.ne', sub_div, mul_div_cancel_right₀ _ hx'.ne']
    apply (le_div_iff₀ hx').2
    rw [hcount]
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) (count P (x % period))]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
    have hr : count P (x % period) ≤ period :=
      (by simpa [count] using card_filter_le (s := range (x % period)) (p := P) :
        count P (x % period) ≤ x % period).trans (Nat.mod_lt _ hp0).le
    have hr' : (count P (x % period) : ℝ) ≤ period := by exact_mod_cast hr
    have hx' : (0 : ℝ) < x := by positivity
    rw [hcount]
    rw [add_div, mul_div_cancel_right₀ _ hx'.ne']
    gcongr
    linarith [mul_nonneg hd0 (Nat.cast_nonneg (α := ℝ) (x % period))]

private theorem interval_periodic (n m : ℕ) :
    Function.Periodic (erdos692ExactlyOneDivisorIn n m) ((Ioo n m).lcm id) := by
  intro k
  apply propext
  apply existsUnique_congr
  intro d
  by_cases hd : d ∈ Ioo n m
  · have hdp : d ∣ (Ioo n m).lcm id := dvd_lcm hd
    obtain ⟨hn, hm⟩ := mem_Ioo.mp hd
    simp only [hn, hm, true_and]
    exact (Nat.dvd_add_iff_left hdp).symm
  · rw [mem_Ioo] at hd
    constructor <;> intro h <;> exact (hd ⟨h.1, h.2.1⟩).elim

private theorem exact_count_iff (n m k : ℕ) : erdos692ExactlyOneDivisorIn n m k ↔
    ((Ioo n m).filter fun d => d ∣ k).card = 1 := by
  classical
  rw [card_eq_one]
  constructor
  · rintro ⟨d, hd, huniq⟩
    refine ⟨d, ?_⟩
    ext j
    simp only [mem_filter, mem_Ioo, mem_singleton]
    exact ⟨fun h => huniq j ⟨h.1.1, h.1.2, h.2⟩, fun h => h ▸ ⟨⟨hd.1, hd.2.1⟩, hd.2.2⟩⟩
  · rintro ⟨d, hd⟩
    have hmem (j : ℕ) : n < j ∧ j < m ∧ j ∣ k ↔ j = d := by
      rw [← mem_singleton, ← hd, mem_filter, mem_Ioo]
      tauto
    exact ⟨d, (hmem d).2 rfl, fun j hj => (hmem j).1 hj⟩

private theorem interval_density (n m : ℕ) :
    erdos692HasDensity {k | erdos692ExactlyOneDivisorIn n m k}
      (erdos692PeriodDensity n m : ℝ) := by
  have hpos : 0 < (Ioo n m).lcm id := by
    apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    intro d hd
    exact Nat.ne_of_gt (Nat.zero_le n |>.trans_lt (mem_Ioo.mp hd).1)
  have h := periodic_density _ hpos (interval_periodic n m)
  simpa only [count, exact_count_iff, erdos692PeriodDensity, Rat.cast_div, Rat.cast_natCast] using h

private theorem avoidance_density (a b : ℕ) :
    erdos692HasDensity {k | ∀ p ∈ (Ioc a b).filter Nat.Prime, ¬ p ∣ k}
      (erdos692PrimeAvoidance a b : ℝ) := by
  classical
  let primes := (Ioc a b).filter Nat.Prime
  let period := ∏ p ∈ primes, p
  have hpos : 0 < period :=
    Finset.prod_pos (fun p hp => ((mem_filter.mp hp).2).pos)
  have hfac : period.primeFactors = primes := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hpos.ne']
    constructor
    · intro hp
      have hprime : Nat.Prime p := hp.1
      obtain ⟨r, hr, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (S := primes) id).mp hp.2
      have hpr := (mem_filter.mp hr).2
      have heq := (Nat.prime_dvd_prime_iff_eq hprime hpr).mp hdiv
      simpa only [heq] using hr
    · intro hp
      exact ⟨(mem_filter.mp hp).2, Finset.dvd_prod_of_mem _ hp⟩
  have hcop (k : ℕ) : (∀ p ∈ primes, ¬ p ∣ k) ↔ period.Coprime k := by
    constructor
    · intro h
      by_contra hc
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show period.gcd k ≠ 1 from hc)
      have hperiod : p ∣ period := hd.trans (Nat.gcd_dvd_left _ _)
      have hmem : p ∈ primes := by rw [← hfac, Nat.mem_primeFactors_of_ne_zero hpos.ne']; exact ⟨hp, hperiod⟩
      exact h p hmem (hd.trans (Nat.gcd_dvd_right _ _))
    · intro h p hp hdiv
      have hpd : p ∣ period := Finset.dvd_prod_of_mem _ hp
      exact ((mem_filter.mp hp).2.ne_one) (Nat.eq_one_of_dvd_coprimes h hpd hdiv)
  have h := periodic_density (period.Coprime ·) hpos (Nat.periodic_coprime period)
  have hratio : (period.totient : ℚ) / (period : ℚ) = erdos692PrimeAvoidance a b := by
    rw [Nat.totient_eq_mul_prod_factors, hfac, mul_comm, mul_div_cancel_right₀ _ (by positivity)]
    simp [erdos692PrimeAvoidance, primes, one_div]
  have hcast := congrArg (fun q : ℚ => (q : ℝ)) hratio
  push_cast at hcast
  change erdos692HasDensity {k | ∀ p ∈ primes, ¬ p ∣ k} _
  simp only [hcop]
  have heq : count (period.Coprime ·) period = period.totient := by
    unfold count Nat.totient
    congr 1
    ext k
    simp only [mem_filter]
  rw [heq] at h
  rw [← hcast]
  exact h

private theorem cutoff_nonempty (n a : ℕ) : (erdos692PrimeCutoff n a).Nonempty := by
  classical
  let reciprocals : ℕ → ℝ := Set.indicator {p | p.Prime} (fun p => 1 / (p : ℝ))
  have hnonneg (p : ℕ) : 0 ≤ reciprocals p :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp
    not_summable_one_div_on_primes
  let threshold : ℝ := 2 * ((n : ℝ) + 1)
  let initialSum := ∑ p ∈ range (a + 1), reciprocals p
  have hev := (tendsto_atTop.1 hdiv (initialSum + threshold)).and
    (eventually_ge_atTop (a + 2))
  obtain ⟨N, hN₁, hN₂⟩ := hev.exists
  let b := N - 1
  have hab : a < b := by dsimp [b]; omega
  have hIco : Ico (a + 1) N = Ioc a b := by
    ext p
    simp only [mem_Ico, mem_Ioc]
    dsimp [b]
    omega
  have hsplit := sum_range_add_sum_Ico reciprocals (show a + 1 ≤ N by omega)
  rw [hIco] at hsplit
  change initialSum + ∑ p ∈ Ioc a b, reciprocals p = _ at hsplit
  rw [← hsplit] at hN₁
  have hsum : threshold ≤ ∑ p ∈ (Ioc a b).filter Nat.Prime, 1 / (p : ℝ) := by
    simpa only [sum_filter, reciprocals, Set.indicator_apply, Set.mem_ofPred_eq] using
      (by linarith : threshold ≤ ∑ p ∈ Ioc a b, reciprocals p)
  have hprod : (erdos692PrimeAvoidance a b : ℝ) ≤
      Real.exp (-(∑ p ∈ (Ioc a b).filter Nat.Prime, 1 / (p : ℝ))) := by
    unfold erdos692PrimeAvoidance
    push_cast
    rw [← sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p hp
      have hpr := (mem_filter.mp hp).2
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
      have hinv := (div_le_one (by positivity : (0 : ℝ) < p)).mpr hp'
      linarith
    · intro p _
      simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-(1 / (p : ℝ)))
  refine ⟨b, hab, ?_⟩
  have hapos : 0 < threshold := by dsimp [threshold]; positivity
  have hexp := Real.add_one_le_exp (∑ p ∈ (Ioc a b).filter Nat.Prime, 1 / (p : ℝ))
  have hlt : threshold < Real.exp (∑ p ∈ (Ioc a b).filter Nat.Prime, 1 / (p : ℝ)) := by
    linarith
  rw [Real.exp_neg, ← one_div] at hprod
  have hbound := hprod.trans_lt (one_div_lt_one_div_of_lt hapos hlt)
  change erdos692PrimeAvoidance a b < 1 / (2 * ((n : ℚ) + 1))
  apply (Rat.cast_lt (K := ℝ)).1
  push_cast
  exact hbound

private theorem upper_density_of_cover (P A B : ℕ → Prop) {d u v : ℝ}
    (hP : erdos692HasDensity {k | P k} d)
    (hA : erdos692HasDensity {k | A k} u) (hB : erdos692HasDensity {k | B k} v)
    (hcover : ∀ k, P k → A k ∨ B k) : d ≤ u + v := by
  classical
  change Tendsto (fun x => (count P x : ℝ) / x) atTop (𝓝 d) at hP
  change Tendsto (fun x => (count A x : ℝ) / x) atTop (𝓝 u) at hA
  change Tendsto (fun x => (count B x : ℝ) / x) atTop (𝓝 v) at hB
  apply le_of_tendsto_of_tendsto' hP (hA.add hB)
  intro x
  have hsub : (range x).filter P ⊆ (range x).filter A ∪ (range x).filter B := by
    intro k hk
    obtain ⟨hx, hp⟩ := mem_filter.mp hk
    exact mem_union.mpr ((hcover k hp).imp (fun ha => mem_filter.mpr ⟨hx, ha⟩)
      (fun hb => mem_filter.mpr ⟨hx, hb⟩))
  have hnat : count P x ≤ count A x + count B x :=
    (card_le_card hsub).trans (card_union_le _ _)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hnat

private theorem singleton_interval (n : ℕ) :
    (erdos692PeriodDensity n (n + 2) : ℝ) = 1 / ((n : ℝ) + 1) := by
  classical
  have hIoo : Ioo n (n + 2) = {n + 1} := by
    ext d
    simp only [mem_Ioo, mem_singleton]
    omega
  unfold erdos692PeriodDensity
  rw [hIoo, lcm_singleton]
  simp only [normalize_eq, id_eq]
  have hcount : ((range (n + 1)).filter
      (fun k => (({n + 1} : Finset ℕ).filter (fun d => d ∣ k)).card = 1)) = {0} := by
    ext k
    rw [mem_filter, mem_range, mem_singleton]
    by_cases h : n + 1 ∣ k
    · simp only [filter_singleton, ite_eq_left h, card_singleton, and_true]
      constructor
      · intro hlt
        exact Nat.eq_zero_of_dvd_of_lt h hlt
      · rintro rfl
        omega
    · simp only [filter_singleton, ite_eq_right h, card_empty, Nat.zero_ne_one, and_false,
        false_iff]
      intro h0
      exact h (h0 ▸ dvd_zero _)
  rw [hcount, card_singleton]
  push_cast
  simp

private theorem density_value (n m : ℕ) :
    erdos692Density n m = (erdos692PeriodDensity n m : ℝ) := by
  classical
  unfold erdos692Density
  have h : ∃ t, erdos692HasDensity {k | erdos692ExactlyOneDivisorIn n m k} t :=
    ⟨_, interval_density n m⟩
  rw [dite_eq_left h]
  exact tendsto_nhds_unique h.choose_spec (interval_density n m)

-- An integer with one qualifying divisor avoids every prime in at least
-- one of the two disjoint blocks below the second cutoff.
private theorem beyond_cutoff {n a b m : ℕ} (ha : a ∈ erdos692PrimeCutoff n n)
    (hb : b ∈ erdos692PrimeCutoff n a) (hm : b < m) :
    erdos692Density n m < erdos692Density n (n + 2) := by
  classical
  have han : n < a := ha.1
  have hab : a < b := hb.1
  have ha' : (erdos692PrimeAvoidance n a : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by
    have ht := (Rat.cast_lt (K := ℝ)).2 ha.2
    push_cast at ht
    exact ht
  have hb' : (erdos692PrimeAvoidance a b : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by
    have ht := (Rat.cast_lt (K := ℝ)).2 hb.2
    push_cast at ht
    exact ht
  have hc := upper_density_of_cover _ _ _ (interval_density n m)
      (avoidance_density n a) (avoidance_density a b) (by
    intro k hk
    by_contra! h
    obtain ⟨p, hp, hpk⟩ := h.1
    obtain ⟨q, hq, hqk⟩ := h.2
    have hp' := mem_Ioc.mp (mem_filter.mp hp).1
    have hq' := mem_Ioc.mp (mem_filter.mp hq).1
    obtain ⟨d, _, huniq⟩ := hk
    have hpd := huniq p ⟨hp'.1, by omega, hpk⟩
    have hqd := huniq q ⟨by omega, by omega, hqk⟩
    omega)
  rw [density_value n m, density_value n (n + 2), singleton_interval]
  have hstrict : (erdos692PrimeAvoidance n a : ℝ) + (erdos692PrimeAvoidance a b : ℝ) <
      1 / ((n : ℝ) + 1) := by
    have hrewrite : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) =
        1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [← hrewrite]
    exact add_lt_add ha' hb'
  exact hc.trans_lt hstrict

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  let ha₀ : ∃ a, a ∈ erdos692PrimeCutoff n n := cutoff_nonempty n n
  let a := Nat.find ha₀
  have ha : a ∈ erdos692PrimeCutoff n n := Nat.find_spec ha₀
  let hb₀ : ∃ b, b ∈ erdos692PrimeCutoff n a := cutoff_nonempty n a
  let b := Nat.find hb₀
  have hb : b ∈ erdos692PrimeCutoff n a := Nat.find_spec hb₀
  have han : n < a := ha.1
  have hab : a < b := hb.1
  have hbmin : n + 2 ≤ b := by omega
  refine ⟨a, b, ⟨ha, fun _ h => Nat.find_min' ha₀ h⟩,
    ⟨hb, fun _ h => Nat.find_min' hb₀ h⟩, fun m _ => interval_density n m, ?_⟩
  intro m
  have hcast (i j : ℕ) : (erdos692PeriodDensity n i : ℝ) ≤ erdos692PeriodDensity n j ↔
      erdos692PeriodDensity n i ≤ erdos692PeriodDensity n j := by exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨hm, hmax⟩
    have hmle : m ≤ b := by
      by_contra! hmb
      exact (not_le_of_gt (beyond_cutoff ha hb hmb)) (hmax (n + 2) le_rfl)
    refine ⟨hm, hmle, fun j hj _ => (hcast j m).1 ?_⟩
    rw [← density_value, ← density_value]
    exact hmax j hj
  · rintro ⟨hm, _, hmax⟩
    refine ⟨hm, fun j hj => ?_⟩
    by_cases hjb : j ≤ b
    · rw [density_value n j, density_value n m]
      exact (hcast j m).2 (hmax j hj hjb)
    · have hbase : erdos692Density n (n + 2) ≤ erdos692Density n m := by
        rw [density_value n (n + 2), density_value n m]
        exact (hcast (n + 2) m).2 (hmax (n + 2) le_rfl hbmin)
      exact (beyond_cutoff ha hb (by omega : b < j)).le.trans hbase
