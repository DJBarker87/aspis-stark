// Transcribe structured values, using the constructor order of Syntax.lean.
fn array<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(",\n  "))
}

fn instr(i: &Instr) -> String {
    use Instr::*;
    match i {
        Add {d,a,b} => format!(".add {d} {a} {b}"),
        Sub {d,a,b} => format!(".sub {d} {a} {b}"),
        Mul {d,a,b} => format!(".mul {d} {a} {b}"),
        Sqr {d,a} => format!(".sqr {d} {a}"),
        MulC {d,a,k} => format!(".mulc {d} {a} {k}"),
        AddC {d,a,k} => format!(".addc {d} {a} {k}"),
        Fma {d,a,b,c} => format!(".fma {d} {a} {b} {c}"),
        SqSub {d,a} => format!(".sqsub {d} {a}"),
        Pack4 {d,v:[a,b,c,e]} => format!(".pack4 {d} {a} {b} {c} {e}"),
        Pma {d,acc,s,v:[a,b,c,e]} => format!(".pma {d} {acc} {s} {a} {b} {c} {e}"),
        Sum {d,r} => format!(".sum {d} {r:?}"),
        Linc {d,t} => format!(".linc {d} {}",array(t, |(a,k)| if *k < PUB_REF {
            format!("({a}, .const {k})")
        } else {format!("({a}, .pub {})", k-PUB_REF)})),
        LdCol {d,col,open} => format!(".ldcol {d} {col} {open}"),
        LdCols {d,col,m,open} => format!(".ldcols {d} {col} {m} {open}"),
        LdPub {d,p} => format!(".ldpub {d} {p}"),
        LdCh {d,i} => format!(".ldch {d} {i}"),
        LdChs {d,i,m} => format!(".ldchs {d} {i} {m}"),
        LdK {d,k} => format!(".ldk {d} {k}"),
        MulP {d,a,p} => format!(".mulp {d} {a} {p}"),
        Sel {d,p,a,b} => format!(".sel {d} {p} {a} {b}"),
        Emit {a} => format!(".emit {a}"),
        EmitSum {a} => format!(".emitsum {a}"),
        SelProd {d,first,len} => format!(".selprod {d} {first} {len}"),
        RowSel {d,row} => format!(".rowsel {d} {row}"),
        SelSum {d,set,hi,lo} => format!(".selsum {d} {set} {hi} {lo}"),
        Dots {d,k,flags,t} => {
            assert!(*flags <= 1);
            format!(".dots {d} {k} {} {}", *flags == 1, array(t, |x| {
                let br = if x.br < PUB_REF {format!(".pool {}",x.br)}
                    else {format!(".pub {}",x.br-PUB_REF)};
                let gate = match x.gate {
                    0 => ".always".to_string(),
                    1 => format!(".ifOne {}",x.gate_pub),
                    2 => format!(".ifZero {}",x.gate_pub),
                    _ => panic!()
                };
                format!("⟨{}, {br}, {gate}⟩", x.src)
            }))
        },
        Pos2 {d,z,s,x,u,blk,loc,rate} => format!(".pos2 {d} {z} {s} {x} {u} {blk} {loc} {rate}"),
        LogUp {d,tbl,z,hi,lo,act,lch} =>
            format!(".logup {d} {tbl} {z} {hi} {lo} {act} {}",
                array(lch, |(a,b,c)| format!("⟨{a}, {b}, {c}⟩"))),
    }
}

fn main() {
    let d = payment_air();
    let p = &d.protocol;
    assert_eq!(d.openings, [IDENTITY,SUCCESSOR,xor(12)]);
    assert_eq!(d.pub_types, [vec![1;41],vec![0;263]].concat());
    assert_eq!((p.lanes,p.helpers,p.links,p.link_degree),(33,4,139,24));
    let pos = d.poseidon.unwrap();
    println!("import StarkGen.Bytecode.Syntax\n\n/- Version 1 payment_air() from aspis-stark-air-payment-tests.\nRegenerate with payment_source.py and payment_emit.rs. -/\nnamespace StarkGen.Bytecode.Payment\n");
    println!("def shape : Shape := ⟨{}, {}, {}, {}, [.identity, .successor, .xor 12], {:?}⟩",
        d.log_rows,d.n_base,d.n_c2,d.n_c1,d.tau);
    println!("def proto : Protocol := ⟨{}, {}, {}, {}, {}, {}, {}, {}, {}, true, {}, {}, {}, {:?}, {}, {}, {}, {}⟩",
        p.log_blowup,p.queries,p.query_blocks,p.query_draws,p.ood_points,p.ood_max_attempts,
        p.sumcheck_degree,p.pre_c2,p.post_c2,p.zk.unwrap(),p.zc,p.theta,p.fold_log_arity,
        p.lanes,p.helpers,p.links,p.link_degree);
    println!("def params : Poseidon2 where");
    for (name,rows) in [("rcInitial",pos.rc_initial),("rcFinal",pos.rc_final)] {
        println!("  {name} i j := ({} : List (List Nat))[i.val]!.getD j.val 0",array(&rows,|r|format!("{r:?}")));
    }
    println!("  rcInternal i := {:?}.getD i.val 0\n  shifts i := {:?}.getD i.val 0",pos.rc_internal,pos.shifts);
    println!("\ndef pool : List Nat := {:?}",d.consts);
    println!("\ndef sets : List RowSet := {}",array(&d.rowsets,|r| format!("⟨{}, {}⟩",r.nl,
        array(&r.groups,|g|format!("⟨{:?}, {:?}⟩",g.lo,g.hi)))));
    assert_eq!(d.tables.len(),1);
    let t = &d.tables[0];
    let mut order = Vec::new();
    let mut pairs = Vec::new();
    for (i,chunk) in t.entries.chunks(16).enumerate() {
        let name = format!("entries{i}");
        println!("\ndef {name} : List Entry := {}", array(chunk,|e|format!("⟨{}, {}, {}, {}, {}, {}, {}⟩",
            e.side,e.block,e.lo,e.tag_delta,e.window,e.cond,e.cond_pub)));
        pairs.push(name);
    }
    for e in &t.entries {
        if e.side < t.n_p { order.push(e.tag_delta); }
    }
    let mut sorted = order.clone();
    sorted.sort();
    assert_eq!(sorted,(0..139).collect::<Vec<_>>());
    for (i,l) in COPY_LINKS_24.iter().enumerate() { assert_eq!(l.tag-TAG_BASE,i as u32); }
    println!("\ndef tagOrder : List Nat := {order:?}");
    println!("\ndef table : Table := ⟨{}, {}, {}, {}, {}, {},\n  {}⟩", t.n_p,t.n_c,t.nl,t.n_lanes,
        t.tag_base,array(&t.windows,|w|match w {
            Window::Direct{start,len} => format!(".direct {start} {len}"),
            Window::Concat{a,b} => format!(".concat {a} {b}")
        }), pairs.join(" ++ "));
    let prog = &d.program;
    let end = prog.len() - 43;
    assert!(matches!(prog[9],Instr::Pos2{..}));
    assert!(matches!(prog[end],Instr::SelSum{..}));
    let block = |name:&str, code:&[Instr]| println!("\ndef {name} : List Instr :=\n  {}",array(code,instr));
    block("loads",&prog[..8]);
    block("poseidon",&prog[8..10]);
    let mut body = Vec::new();
    for (i,chunk) in prog[10..end].chunks(16).enumerate() {
        let name = format!("packed{i}");
        block(&name, chunk);
        body.push(name);
    }
    println!("\ndef packed : List Instr :=\n  {}",body.join(" ++ "));
    block("lookup",&prog[end..end+3]);
    block("emit",&prog[end+3..end+36]);
    block("tail",&prog[end+36..]);
    println!("\ndef payment_description : Description :=\n  ⟨shape, proto, List.replicate 41 .bit ++ List.replicate 263 .base, pool, some params,\n   sets, [table], {}, loads ++ poseidon ++ packed ++ lookup ++ emit ++ tail, 1, false, false, false, [], 69, (347,347,307)⟩\n\nend StarkGen.Bytecode.Payment",d.n_regs);
    eprintln!("{} instructions, {} registers, {} packed blocks",prog.len(),d.n_regs,body.len());
}
