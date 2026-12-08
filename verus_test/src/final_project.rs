use vstd::prelude::*;

verus! {

    // Constants -------------------------------------------------------

    // Compass headings indexed 0-7 and step by 45 degrees
    // 0 = N
    // 1 = NE
    // 2 = E
    // 3 = SE
    // 4 = S
    // 5 = SW
    // 6 = W
    // 7 = NW
    pub open spec fn num_compass_headings() -> int { 8 }

    // The aircraft must never go below this altitude (feet).
    pub open spec fn ground_altitude() -> int { 0 }

    // Altitude threshold for safety of flight (SOF)
    // the automatic pull-up engages at or
    // below this altitude while descending.
    pub open spec fn pull_up_altitude() -> int { 5000 }

    // Worst descent rate (ft per tick) when the pull-up engages.
    // 700 ft/s is roughly a 60 degree dive at about 500 knots.
    pub open spec fn max_descent() -> int { 700 }

    // While pulling up, vertical speed improves by this much every tick.
    // 128 ft/s per second is about 4 g of extra vertical acceleration.
    pub open spec fn pull_rate() -> int { 128 }

    // Structural load limit in milli-g (9 g).
    pub open spec fn g_limit_milli() -> int { 9000 }

    // Load factor in milli-g while pulling: 1 g plus the extra vertical
    // acceleration (pull_rate ft/s per second, with g = 32 ft/s^2).
    pub open spec fn pull_load_factor_milli_gs() -> int {
        1000 + pull_rate() * 1000 / 32
    }

    pub open spec fn reasonable_turn_speed() -> int { 500 }

    // rule is to add 2 milli g for each speed unit
    pub open spec fn turn_speed_unit_increase_metric() -> int { 2 }

    pub open spec fn turn_load_factor_milli_gs(s: FlightState) -> int {
        1000 + s.speed * turn_speed_unit_increase_metric()
    }

    pub open spec fn turn_load_factor_max() -> int {
        // 1000 = 1g in milli g units
        // 1000 + 500 * 2 = 2000 milli-g = 2 g
        1000 + reasonable_turn_speed() * turn_speed_unit_increase_metric()
    }

    // State -----------------------------------------------------------
    pub struct FlightState {
        pub altitude: int,
        pub heading: int,  // compass index, see num_compass_headings()
        pub speed: int,
        pub vertical_speed: int, // ft per tick, neg = descending 
    }

    pub open spec fn flight_state_correct(s: FlightState) -> bool {
        &&& s.altitude >= ground_altitude()
        &&& 0 <= s.heading < num_compass_headings()
        &&& s.speed >= 0 
    }

    // Initialize FlightState on ground, facing N, and stopped
    pub open spec fn init_state() -> FlightState {
        FlightState{ altitude: 0, heading: 0, speed: 0 , vertical_speed: 0 }
    }

    pub proof fn init_flight_state_correct()
        ensures
            flight_state_correct(init_state()),
    {

    }

    // Stick ---------------------------------------------------------------------------
    mod stick {
        use vstd::prelude::*;
        use super::*;

        pub open spec fn move_up(s: FlightState, amount: int) -> FlightState
            recommends
                amount > 0 && s.altitude + amount >= ground_altitude(),
        {
            // increase altitude in FlightState s
            FlightState { 
                altitude: s.altitude + amount, 
                heading: s.heading, 
                speed: s.speed,
                vertical_speed: s.vertical_speed, 
            }
        }

        pub open spec fn move_down(s: FlightState, amount: int) -> FlightState
            recommends
                amount > 0 && s.altitude - amount >= ground_altitude(),
        {
            FlightState {
                altitude: s.altitude - amount,
                heading: s.heading,
                speed: s.speed,
                vertical_speed: s.vertical_speed,
            }
        }

        pub open spec fn move_right(s: FlightState, steps: int) -> FlightState 
            recommends
                steps > 0 && 0 <= s.heading && s.heading < num_compass_headings(),
        {
            FlightState {
                altitude: s.altitude,
                heading: (s.heading + steps) % num_compass_headings(),
                speed: s.speed,
                vertical_speed: s.vertical_speed,
            }
        }

        pub open spec fn move_left(s: FlightState, steps: int) -> FlightState
            recommends
                steps > 0 && 0 <= s.heading && s.heading < num_compass_headings(),
        {
            FlightState {
                altitude: s.altitude,
                heading: (s.heading - (steps % num_compass_headings()) + num_compass_headings()) % num_compass_headings(),
                speed: s.speed,
                vertical_speed: s.vertical_speed,
            }
        }

        // Lemmas about altitude changes
        pub proof fn move_up_increases_altitude(s: FlightState, amount: int)
            requires
                amount > 0,
            ensures
                move_up(s, amount).altitude == s.altitude + amount,
                move_up(s, amount).altitude > s.altitude,
        {
            assert(move_up(s, amount).altitude == s.altitude + amount);
        }

        pub proof fn move_down_decreases_altitude_safely(
            s: FlightState,
            amount: int,
        )
            requires
                amount > 0,
                s.altitude - amount >= ground_altitude(),
            ensures
                move_down(s, amount).altitude == s.altitude - amount,
                move_down(s, amount).altitude < s.altitude,
                move_down(s, amount).altitude >= ground_altitude(),
        {
            assert(move_down(s, amount).altitude == s.altitude - amount);
        }
    }

    // Throttle ----------------------------------------------------------------------
    mod throttle {
        use vstd::prelude::*;
        use super::*;

        pub open spec fn speed_up(s: FlightState, amount: int) -> FlightState
            recommends
                amount > 0 && s.speed >= 0,
        {
            FlightState {
                altitude: s.altitude,
                heading: s.heading,
                speed: s.speed + amount,
                vertical_speed: s.vertical_speed,
            }
        }

        pub open spec fn speed_down(s: FlightState, amount: int) -> FlightState
            recommends
                amount > 0 && amount <= s.speed,
        {
            FlightState {
                altitude: s.altitude,
                heading: s.heading,
                speed: s.speed - amount,
                vertical_speed: s.vertical_speed,
            }
        }

        // Lemmas about speed changes
        pub proof fn speed_up_increases_speed(s: FlightState, amount: int)
            requires
                amount > 0,
            ensures
                speed_up(s, amount).speed == s.speed + amount,
                speed_up(s, amount).speed > s.speed,
        {
            assert(speed_up(s, amount).speed == s.speed + amount);
        }

        pub proof fn speed_down_decreases_speed_safely(
            s: FlightState,
            amount: int,
        )
            requires
                amount > 0,
                amount <= s.speed,
            ensures
                speed_down(s, amount).speed == s.speed - amount,
                speed_down(s, amount).speed < s.speed,
                speed_down(s, amount).speed >= 0,
        {
            assert(speed_down(s, amount).speed == s.speed - amount);
        }
    }

    // Pullup mechanism ----------------------------------------------------------------------
    // The plane can go bellow the set amount of feet only if descending
    //  at a reasonable speed or "ticks". Instead vertical speed is tracked and must be at 0.
    mod pullup {
        use vstd::prelude::*;
        use super::*;

        // Vertical speed after one pulling tick: climb toward 0 and stop there (level).
        pub open spec fn next_vertical_speed(v: int) -> int {
            if v + pull_rate() > 0 {
                0
            } else {
                v + pull_rate()
            }
        }

        // One tick of pull-up: move at the current vertical speed, then pull.
        // Only meaningful for vertical_speed <= 0.
        pub open spec fn pull_step(s: FlightState) -> FlightState
            recommends
                s.vertical_speed <= 0,
        {
            FlightState {
                altitude: s.altitude + s.vertical_speed,
                heading: s.heading,
                speed: s.speed,
                vertical_speed: next_vertical_speed(s.vertical_speed),
            }
        }

        // State after n pull-up ticks.
        pub open spec fn pull_after(s: FlightState, n: nat) -> FlightState
            decreases n,
        {
            if n == 0 {
                s
            } else {
                pull_after(pull_step(s), (n - 1) as nat)
            }
        }

        // How far below zero the vertical speed is (0 if not descending).
        // Only used as the termination measure.
        pub open spec fn descent(v: int) -> int {
            if v < 0 {
                -v
            } else {
                0
            }
        }

        // Total altitude still to be lost before the vertical speed reaches
        // 0 while pulling up.
        pub open spec fn recovery_loss(v: int) -> int
            decreases descent(v),
        {
            if v >= 0 {
                0
            } else {
                -v + recovery_loss(next_vertical_speed(v))
            }
        }

        // The invariant: even after paying the whole recovery, the aircraft
        // is still at or above the ground.
        pub open spec fn margin_ok(s: FlightState) -> bool {
            s.altitude - recovery_loss(s.vertical_speed) >= ground_altitude()
        }

        // ---- Lemmas about recovery_loss ----

        pub proof fn recovery_loss_nonneg(v: int)
            ensures
                recovery_loss(v) >= 0,
            decreases descent(v),
        {
            if v < 0 {
                recovery_loss_nonneg(next_vertical_speed(v));
            }
        }

        // Descending faster never costs less altitude to recover from.
        pub proof fn recovery_loss_monotone(a: int, b: int)
            requires
                a <= b,
            ensures
                recovery_loss(b) <= recovery_loss(a),
            decreases descent(a),
        {
            recovery_loss_nonneg(a);
            recovery_loss_nonneg(b);
            if a < 0 && b < 0 {
                recovery_loss_monotone(next_vertical_speed(a), next_vertical_speed(b));
            }
        }

        // The concrete worst case. With max_descent = 700 and pull_rate = 128
        // the descent rates are 700, 572, 444, 316, 188, 60 and then level,
        // so the total loss is 2280 ft.
        // If Verus does not accept the single reveal_with_fuel, replace it
        // with a chain of asserts from the bottom up:
        //   recovery_loss(0) == 0, recovery_loss(-60) == 60,
        //   recovery_loss(-188) == 248, ... recovery_loss(-700) == 2280.
        // If you change max_descent or pull_rate, update the 2280 too.
        pub proof fn max_descent_loss_value()
            ensures
                recovery_loss(-max_descent()) == 2280,
        {
            reveal_with_fuel(recovery_loss, 8);
        }

        // ---- The pull-up keeps the margin ----

        // One pull-up tick does not change altitude - recovery_loss, so the
        // invariant carries over exactly.
        pub proof fn pull_step_keeps_margin(s: FlightState)
            requires
                s.vertical_speed <= 0,
                margin_ok(s),
            ensures
                pull_step(s).vertical_speed <= 0,
                margin_ok(pull_step(s)),
        {
            if s.vertical_speed < 0 {
                // Unroll the loss once, this tick's descent is paid out of the remaining loss.
                assert(recovery_loss(s.vertical_speed)
                    == -s.vertical_speed + recovery_loss(next_vertical_speed(s.vertical_speed)));
            } else {
                // Already level: nothing changes.
                assert(s.vertical_speed == 0);
                assert(recovery_loss(0) == 0);
                assert(next_vertical_speed(0) == 0);
            }
        }

        // For any number of pull-up ticks the margin holds, so the aircraft
        // is never below the ground. Heading and speed are untouched.
        pub proof fn pullup_never_hits_ground(s: FlightState, n: nat)
            requires
                s.vertical_speed <= 0,
                margin_ok(s),
            ensures
                pull_after(s, n).vertical_speed <= 0,
                margin_ok(pull_after(s, n)),
                pull_after(s, n).altitude >= ground_altitude(),
                pull_after(s, n).heading == s.heading,
                pull_after(s, n).speed == s.speed,
            decreases n,
        {
            recovery_loss_nonneg(s.vertical_speed);
            if n > 0 {
                pull_step_keeps_margin(s);
                pullup_never_hits_ground(pull_step(s), (n - 1) as nat);
            }
        }

        // Engaging at 5,000 ft is early enough. The aircraft crossed 5,000 ft
        // on the previous tick descending at most max_descent, so at engage
        // it is at least pull_up_altitude - max_descent = 4,300 ft up. The
        // worst recovery costs 2,280 ft, leaving a 2,020 ft margin.
        pub proof fn trigger_is_early_enough(s: FlightState)
            requires
                pull_up_altitude() - max_descent() <= s.altitude,
                -max_descent() <= s.vertical_speed,
                s.vertical_speed <= 0,
            ensures
                margin_ok(s),
        {
            recovery_loss_monotone(-max_descent(), s.vertical_speed);
            max_descent_loss_value();
        }

        // Any descent rate in the modeled range reaches vertical speed 0
        // within six pull-up ticks.
        pub proof fn six_pull_steps_reach_level(s: FlightState)
            requires
                -max_descent() <= s.vertical_speed <= 0,
            ensures
                pull_after(s, 6).vertical_speed == 0,
        {
            reveal_with_fuel(pull_after, 8);

            let v0 = s.vertical_speed;
            let v1 = next_vertical_speed(v0);
            let v2 = next_vertical_speed(v1);
            let v3 = next_vertical_speed(v2);
            let v4 = next_vertical_speed(v3);
            let v5 = next_vertical_speed(v4);
            let v6 = next_vertical_speed(v5);

            // Each tick improves vertical speed by 128, stopping at zero.
            assert(-572 <= v1 <= 0);
            assert(-444 <= v2 <= 0);
            assert(-316 <= v3 <= 0);
            assert(-188 <= v4 <= 0);
            assert(-60 <= v5 <= 0);
            assert(v6 == 0);

            assert(pull_after(s, 6).vertical_speed == v6);
        }
    }

    // Proofs ------------------------------------------------------------------------------
    // 1. pull up at 5,000 feet
    // 2. turning at reasonable speed, not causing too many Gs
    // 3. pulling up at reasonable speed, not causing too much Gs
    // 4. plane level with ground

    // Proof 1: pulling up at 5,000 feet
    proof fn pull_up_at_5000_feet(s: FlightState, n: nat) 
        requires
            flight_state_correct(s),
            pull_up_altitude() - max_descent() <= s.altitude <= pull_up_altitude(),
            -max_descent() <= s.vertical_speed <= 0,
        ensures
            flight_state_correct(pullup::pull_after(s, n)),
    {
        pullup::trigger_is_early_enough(s);
        pullup::pullup_never_hits_ground(s, n);
    }

    // Proof 2: turning at reasonable/safe speed, not too many Gs
    proof fn turn_at_reasonable_speed_when_turning_right(s: FlightState)
        requires
            flight_state_correct(s),
            s.speed <= reasonable_turn_speed(), // speed is within threshold
        ensures
            flight_state_correct(stick::move_right(s, 1)),
            turn_load_factor_milli_gs(s) <= g_limit_milli(),
    {
        // speed is within threshold
        assert(s.speed >= 0);
        assert(turn_load_factor_milli_gs(s) <= turn_load_factor_max());
        assert(turn_load_factor_max() <= g_limit_milli());

        // Turn is correct
        let turned = stick::move_right(s, 1);
        assert(turned.altitude == s.altitude);
        assert(turned.speed == s.speed);
        assert(turned.heading == (s.heading + 1) % num_compass_headings());
        assert(0 <= turned.heading < num_compass_headings());
    }

    proof fn turn_at_reasonable_speed_when_turning_left(s: FlightState)
        requires
            flight_state_correct(s),
            s.speed <= reasonable_turn_speed(), // speed is within threshold
        ensures
            flight_state_correct(stick::move_left(s, 1)),
            turn_load_factor_milli_gs(s) <= g_limit_milli(),
    {
        // speed is within threshold
        assert(s.speed >= 0);
        assert(turn_load_factor_milli_gs(s) <= turn_load_factor_max());
        assert(turn_load_factor_max() <= g_limit_milli());

        // Turn is correct
        let turned = stick::move_left(s, 1);
        assert(turned.altitude == s.altitude);
        assert(turned.speed == s.speed);
        assert(turned.heading == (s.heading - (1 as int % num_compass_headings()) + num_compass_headings()) % num_compass_headings());
        assert(0 <= turned.heading < num_compass_headings());
    }

    // Proof 3: pulling up at reasonable speed, not too many Gs
    pub proof fn pull_up_within_g_limit()
        ensures
            pull_load_factor_milli_gs() <= g_limit_milli(),
    {
        // 1 g baseline + the load from the modeled pull rate = 5,000 milli-g.
        assert(pull_load_factor_milli_gs() == 5000);
        assert(g_limit_milli() == 9000);
        assert(5000 <= 9000);
    }

    // Proof 4: after six pull-up ticks, the plane is level and above ground.
    proof fn plane_levels_above_ground(s: FlightState)
        requires
            flight_state_correct(s),
            pull_up_altitude() - max_descent() <= s.altitude <= pull_up_altitude(),
            -max_descent() <= s.vertical_speed <= 0,
        ensures
            pullup::pull_after(s, 6).vertical_speed == 0,
            pullup::pull_after(s, 6).altitude >= ground_altitude(),
            flight_state_correct(pullup::pull_after(s, 6)),
    {
        pullup::trigger_is_early_enough(s);
        pullup::pullup_never_hits_ground(s, 6);
        pullup::six_pull_steps_reach_level(s);

        assert(pullup::pull_after(s, 6).heading == s.heading);
        assert(pullup::pull_after(s, 6).speed == s.speed);
    }
}

fn main() {}
    