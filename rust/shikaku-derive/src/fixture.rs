//! Decode the four lines preceding the original source in the compiler's
//! agreement file. The VM validates the program and reconciles the host
//! length and capture slots before running the implementation.

pub(super) struct Fixture<'a> {
    pub label: &'a str,
    pub length: usize,
    pub bindings: Vec<(u8, &'a str)>,
    pub program: Vec<u8>,
}

fn name(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 64
        && s.bytes()
            .enumerate()
            .all(|(i, b)| b == b'_' || b.is_ascii_alphabetic() || (i > 0 && b.is_ascii_digit()))
}

pub(super) fn parse<'a>(text: &'a str, source: &str) -> Result<Fixture<'a>, &'static str> {
    // Splitting only the header preserves comments, CRLFs and the final
    // newline. A stale name can misidentify a field even when the entire
    // instruction stream is unchanged.
    let mut lines = text.splitn(5, '\n');
    let (Some("SHK-AGREEMENT-1"), Some(host), Some(locals), Some(code), Some(original)) = (
        lines.next(),
        lines.next(),
        lines.next(),
        lines.next(),
        lines.next(),
    ) else {
        return Err("invalid Shikaku agreement header");
    };
    if original != source {
        return Err("stale agreement file: the Shikaku source has changed");
    }

    // At most 1024 fields can fit, and each integer consumes at most
    // 64 bits. Bound the array length before emitting a Rust type.
    let (label, size) = host.split_once(' ').ok_or("missing array length")?;
    let length = size.parse().map_err(|_| "invalid array length")?;
    if !name(label) || length > 1024 * 8 {
        return Err("invalid input name or array length");
    }

    let mut bindings = Vec::new();
    for field in locals.split_ascii_whitespace() {
        let (index, key) = field.split_once(':').ok_or("missing capture name")?;
        let slot = index.parse().map_err(|_| "invalid capture slot")?;
        if bindings.len() == 32
            || !name(key)
            || bindings.iter().any(|&(i, k)| i == slot || k == key)
        {
            return Err("invalid, repeated or excessive pattern bindings");
        }
        bindings.push((slot, key));
    }
    let program = code
        .split_ascii_whitespace()
        .map(str::parse)
        .collect::<Result<Vec<u8>, _>>()
        .map_err(|_| "invalid program byte")?;
    if program.is_empty() {
        return Err("missing agreement program");
    }
    Ok(Fixture {
        label,
        length,
        bindings,
        program,
    })
}

#[cfg(test)]
mod tests {
    use super::parse;

    #[test]
    fn names_and_source_travel_with_the_program() {
        let source = "// velocity\r\n// □";
        let text = format!("SHK-AGREEMENT-1\nmessage 3\n255:channel 254:key\n83 72\n{source}");
        let data = parse(&text, source).unwrap();
        assert_eq!((data.label, data.length), ("message", 3));
        assert_eq!(data.bindings, [(255, "channel"), (254, "key")]);
        assert_eq!(data.program, [83, 72]);
        assert!(parse(&text, "// velocity\n// □").is_err());
        for bad in ["255:key", "254:channel", "254:!", "254:"] {
            assert!(parse(&text.replace("254:key", bad), source).is_err());
        }
        assert!(parse(&text.replace("83 72", "256"), source).is_err());
        assert!(parse(&text.replace("message 3", "message 8193"), source).is_err());
    }
}
