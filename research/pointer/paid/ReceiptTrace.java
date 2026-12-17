package battlecode.world;

import battlecode.common.Transaction;
import java.io.*;
import java.util.*;

// Runs in the engine. The player sees only the original controller interface.
final class ReceiptTrace {
    private static final IdentityHashMap<Transaction, Integer> keys = new IdentityHashMap<>();
    private static final IdentityHashMap<Transaction, String> payers = new IdentityHashMap<>();
    private static final int target = Integer.getInteger("sample.target", 0);
    private static final PrintWriter log;
    private static Transaction substitute;
    static {
        try {
            log = new PrintWriter(System.getProperty("sample.path"), "UTF-8");
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }

    static void command(int round, Object team, int robot, String op, Object... args) {
        log.println("C " + round + " " + team + " " + robot + " " + op + " " + Arrays.deepToString(args));
    }

    static void paid(int round, Object team, int robot, Transaction tx, int debit) {
        int key = keys.size() + 1;
        keys.put(tx, key);
        payers.put(tx, team.toString());
        log.println("P " + round + " " + team + " " + robot + " " + key + " "
            + tx.getCost() + " " + debit + " " + tx.getSerializedMessage());
    }

    static void block(int round, List<Transaction> block) {
        log.print("B " + round);
        for (Transaction tx : block) log.print(" " + keys.get(tx));
        log.println();
    }

    static void read(int round, Object team, int robot, int block, Transaction[] txs) {
        log.print("R " + round + " " + team + " " + robot + " " + block);
        for (Transaction tx : txs) log.print(" " + keys.get(tx));
        log.println();
        for (int i = 0; i < txs.length; i++) {
            Transaction original = txs[i];
            if (keys.get(original) != target || payers.get(original).equals(team.toString())) continue;
            if (substitute == null) {
                int[] words = original.getMessage();
                int cost = original.getCost();
                if ("fee".equals(System.getProperty("sample.probe"))) {
                    cost += cost == Integer.MAX_VALUE ? -1 : 1;
                } else {
                    Arrays.fill(words, Arrays.equals(words, new int[7]) ? 1 : 0);
                }
                try {
                    java.lang.reflect.Field id = Transaction.class.getDeclaredField("id");
                    id.setAccessible(true);
                    substitute = new Transaction(cost, words, id.getInt(original));
                } catch (ReflectiveOperationException e) {
                    throw new IllegalStateException(e);
                }
            }
            txs[i] = substitute;
            log.println("X " + target + " " + substitute.getCost() + " " + substitute.getSerializedMessage());
        }
    }

    static void finish(int round) {
        log.println("E " + round);
        if (log.checkError()) throw new IllegalStateException("trace write failed");
        if (round == 30) {
            log.close();
            System.exit(0);
        }
    }
}
