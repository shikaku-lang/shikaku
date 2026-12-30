//! How many results must a proposed evaluation order keep live?
//!
//! A compiler supplies the graph and its outputs. A scheduler proposes
//! an order. For example, evaluate a pair of inputs and combine them
//! before starting the other pair. This saves one slot.
//! A caller can check this claim without running the scheduler.
//!
//! ```
//! use shikaku_extensions::graph::peak_live;
//!
//! // Nodes 4 and 5 combine pairs. Nodes 6 and 7 both use node 4.
//! const INPUTS: [&[usize]; 8] = [&[], &[], &[], &[], &[0, 1], &[2, 3], &[4, 5], &[4, 6]];
//! const PEAK: Option<usize> = peak_live(&INPUTS, &[7], &[3, 2, 5, 1, 0, 4, 6, 7]);
//! assert_eq!(PEAK, Some(3));
//! assert_eq!(peak_live(&INPUTS, &[7], &[0, 1, 2, 3, 4, 5, 6, 7]), Some(4));
//! ```

/// Check a topological order and return its peak number of live values.
///
/// Each node in `0..N` produces one value. Its inputs are the nodes in
/// `dependencies[node]`. Immediately after a step, a computed value is
/// live if a later step uses it or it belongs to `outputs`. Repeated uses
/// share a slot. A result may reuse a slot freed by its own step. A dead
/// result needs no slot. This model excludes spills and recomputation.
///
/// Return `None` for an invalid index or an order that fails to list each
/// node exactly once after all its inputs. This also rejects every order
/// for a cyclic graph. A valid order can have peak zero.
///
/// The checker visits each node and each input occurrence at most
/// twice, and each output once. Scratch storage is one
/// `[Option<usize>; N]` array.
pub const fn peak_live<const N: usize>(
    dependencies: &[&[usize]; N],
    outputs: &[usize],
    order: &[usize],
) -> Option<usize> {
    // N distinct in-range nodes cover the graph. Record a node only
    // after seeing all its inputs, so even a self-reference fails.
    if order.len() != N {
        return None;
    }
    let mut last = [None; N];
    let mut step = 0;
    while step < N {
        let node = order[step];
        if node >= N || last[node].is_some() {
            return None;
        }

        // A new value starts with an empty lifetime. Each later use
        // extends it through that step. Steps increase, so the final
        // write records the last use even with repeated inputs.
        let inputs = dependencies[node];
        let mut i = 0;
        while i < inputs.len() {
            let input = inputs[i];
            if input >= N || last[input].is_none() {
                return None;
            }
            last[input] = Some(step);
            i += 1;
        }
        last[node] = Some(step);
        step += 1;
    }

    // A caller consumes every output after the final step. Assigning
    // that same boundary twice still keeps only one copy live.
    let mut i = 0;
    while i < outputs.len() {
        let output = outputs[i];
        if output >= N {
            return None;
        }
        last[output] = Some(N);
        i += 1;
    }

    // The first pass checked every index. At entry to each step, live
    // counts the earlier values whose last use is at or past this step.
    // Retire each expiring input once, before counting the result.
    let mut live = 0usize;
    let mut peak = 0;
    step = 0;
    while step < N {
        let node = order[step];
        let inputs = dependencies[node];
        let mut i = 0;
        while i < inputs.len() {
            let input = inputs[i];
            if matches!(last[input], Some(end) if end == step) {
                last[input] = None;
                let Some(after) = live.checked_sub(1) else {
                    return None;
                };
                live = after;
            }
            i += 1;
        }

        // Only a result needed beyond its own step adds a slot. At
        // most one value per completed node is live, so live never
        // exceeds N. No counter needs to hold the total edge count.
        if matches!(last[node], Some(end) if end > step) {
            let Some(after) = live.checked_add(1) else {
                return None;
            };
            live = after;
            if live > peak {
                peak = live;
            }
        }
        step += 1;
    }
    Some(peak)
}
